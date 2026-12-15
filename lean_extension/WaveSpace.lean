module

public import WaveSum

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The algebraic space of centered lifts and its joint complement.
Only finitely many more constraints are needed on their sum. -/

variable {n : ℕ} {a : ℝ} {p q : ℝ → ℝ} {v : CSimplex n}

lemma Local.zero (a : ℝ) : Local a (fun _ => 0) :=
  ⟨BFn.const _,fun _ h => (h rfl).elim⟩

lemma Local.add (hp : Local a p) (hq : Local a q) : Local a (fun t => p t+q t) := by
  refine ⟨hp.toBFn.add hq.toBFn,fun t h => ?_⟩
  by_contra hx
  exact h (by rw [hp.off hx,hq.off hx,zero_add])

lemma Local.mul (hp : Local a p) (c : ℝ) : Local a (fun t => c*p t) :=
  ⟨(BFn.const c).mul hp.toBFn,fun t h => hp.supp t (right_ne_zero_of_mul h)⟩

lemma zeroMean_mul (h : MeanZero a p) (c : ℝ) : MeanZero a (fun t => c*p t) := by
  unfold MeanZero at *
  rw [integral_const_mul,h,mul_zero]

lemma zeroMean_add (hp : Local a p) (hq : Local a q) (h : MeanZero a p) (k : MeanZero a q) :
    MeanZero a (fun t => p t+q t) := by
  unfold MeanZero at *
  rw [integral_add (hp.toBFn.intervalInt _ _) (hq.toBFn.intervalInt _ _),h,k,zero_add]

lemma wave_zero (i : Fin (n+1)) (v : CSimplex n) (a : ℝ) :
    wave i v (Local.zero a).toBFn = 0 := by
  apply Lp.ext
  filter_upwards [wave_ae i v (Local.zero a).toBFn,Lp.coeFn_zero ℝ 2 (μSimplex (n+1))]
    with x hx hz
  simp only [hx,hz,atom,zero_mul,Pi.zero_apply]

def lifted (a : ℝ) (v : CSimplex n) : Submodule ℝ (L2Simplex (n+1)) where
  carrier := {f | ∃ (p : Fin (n+1) → ℝ → ℝ) (hp : ∀ i,Local a (p i)),
      (∀ i, MeanZero a (p i)) ∧ (∑ i,wave i v (hp i).toBFn) = f}
  zero_mem' := by
    refine ⟨fun _ => (fun _ => 0),fun _ => Local.zero a,fun _ => by simp [MeanZero],?_⟩
    exact Finset.sum_eq_zero (fun i _ => wave_zero i v a)
  add_mem' := by
    rintro _ _ ⟨p,hp,h₁,rfl⟩ ⟨q,hq,h₂,rfl⟩
    refine ⟨fun i t => p i t+q i t,fun i => (hp i).add (hq i),
      fun i => zeroMean_add (hp i) (hq i) (h₁ i) (h₂ i),?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => wave_add i v (hp i).toBFn (hq i).toBFn
  smul_mem' := by
    rintro c _ ⟨p,hp,h₁,rfl⟩
    refine ⟨fun i t => c*p i t,fun i => (hp i).mul c,
      fun i => zeroMean_mul (h₁ i) c,?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => wave_smul i v (hp i).toBFn c

lemma wave_mem_lifted (i : Fin (n+1)) (v : CSimplex n)
    (hp : Local a p) (h0 : MeanZero a p) :
    wave i v hp.toBFn ∈ lifted a v := by
  let r := fun j => if j=i then (1:ℝ) else 0
  refine ⟨fun j t => r j*p t,fun j => hp.mul (r j),
    fun j => zeroMean_mul h0 (r j),?_⟩
  refine Eq.trans (Finset.sum_congr (s₂:=Finset.univ) rfl
      (fun j _ => wave_smul j v hp.toBFn (r j))) ?_
  simp [r]

def unitBand (a : ℝ) := (Icc 0 a).indicator (fun _ => (1:ℝ))

lemma unitBand_local (a : ℝ) : Local a (unitBand a) :=
  ⟨(BFn.const 1).cut measurableSet_Icc,fun _ h => Set.mem_of_indicator_ne_zero h⟩

lemma unitBand_mass (ha : 0 < a) : (∫ t in Icc 0 a,unitBand a t) = a := by
  rw [unitBand,setIntegral_indicator measurableSet_Icc,Set.inter_self,setIntegral_const,
      smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ha.le,mul_one]

lemma free_of_kills (ha : 0 < a) {r : L2Simplex (n+1)}
    (hr : r ∈ (lifted a v)ᗮ)
    (hz : ∀ i, ⟪wave i v (unitBand_local a).toBFn,r⟫ = 0) :
    Free a v r := by
  intro i p hp
  let c := -(∫ t in Icc 0 a,p t)/a
  have h0 : MeanZero a (fun t => p t + c*unitBand a t) := by
    rw [MeanZero,integral_add (hp.toBFn.intervalInt _ _)
      (((unitBand_local a).toBFn.intervalInt _ _).const_mul _),integral_const_mul,unitBand_mass ha]
    unfold c
    rw [div_mul_cancel₀ _ ha.ne',add_neg_cancel]
  have hw := hp.add ((unitBand_local a).mul c)
  have he := (Submodule.mem_orthogonal _ _).mp hr _ (wave_mem_lifted i v hw h0)
  have hs : wave i v hw.toBFn = wave i v hp.toBFn + c • wave i v (unitBand_local a).toBFn :=
    (wave_add i v hp.toBFn ((unitBand_local a).mul c).toBFn).trans
      (congrArg (wave i v hp.toBFn + ·) (wave_smul i v (unitBand_local a).toBFn c))
  rwa [hs,inner_add_left,real_inner_smul_left,hz,mul_zero,add_zero] at he

def normal (a : ℝ) (v : CSimplex n) (W : Set (L2Simplex (n+1))) :
    Submodule ℝ (L2Simplex (n+1)) where
  carrier := {r | Free a v r ∧ Kills W r}
  zero_mem' := ⟨fun _ _ _ => inner_zero_right _,fun _ _ => inner_zero_right _⟩
  add_mem' := by
    rintro r s ⟨hr,hr'⟩ ⟨hs,hs'⟩
    exact ⟨fun i p hp => by rw [inner_add_right,hr i p hp,hs i p hp,add_zero],
       fun z hz => by rw [inner_add_right,hr' z hz, hs' z hz, add_zero]⟩
  smul_mem' := by
    rintro c r ⟨hr,hr'⟩
    exact ⟨fun i p hp => by rw [real_inner_smul_right,hr i p hp,mul_zero],
       fun z hz => by rw [real_inner_smul_right,hr' z hz,mul_zero]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma finite_separated (U : Submodule ℝ E) {S : Set E} (hS : S.Finite)
    (h : ∀ x ∈ U,Kills S x → x = 0) : FiniteDimensional ℝ U := by
  let T : U →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x z => ⟪z.1,x.1⟫
      map_add' := fun x y => by ext z;exact inner_add_right _ _ _
      map_smul' := fun c x => by ext z;exact real_inner_smul_right _ _ _ }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact h _ x.2 (fun z hz => congrFun hx ⟨z,hz⟩)
  let _ := hS.fintype
  exact FiniteDimensional.of_injective T hi

lemma finite_complement (ha : 0 < a) (v : CSimplex n)
    {W : Set (L2Simplex (n+1))} (hW : W.Finite) :
    FiniteDimensional ℝ ↥((lifted a v ⊔ normal a v W)ᗮ) := by
  let b := fun i => wave i v (unitBand_local a).toBFn
  apply finite_separated _ (hW.union (Set.finite_range b))
  intro x hx hz
  have hl : x ∈ (lifted a v)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr
      fun u hu => (Submodule.mem_orthogonal _ _).mp hx u
        ((le_sup_left : lifted a v ≤ lifted a v ⊔ normal a v W) hu)
  have hm : x ∈ normal a v W :=
    ⟨free_of_kills ha hl (fun i => hz _ (Or.inr ⟨i,rfl⟩)), fun z h => hz z (Or.inl h)⟩
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx x
    ((le_sup_right : normal a v W ≤ lifted a v ⊔ normal a v W) hm))

end
end XorOpenProblems.Count

