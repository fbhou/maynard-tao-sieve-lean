module

public import WeightedPin

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A channel space with a separate profile for each marked face. -/
variable {n : ℕ} {a : ℝ} {p : ℝ → ℝ} {v : Fin (n+1) → CSimplex n}

def lifted (a : ℝ) (v : Fin (n+1) → CSimplex n) : Submodule ℝ (L2Simplex (n+1)) where
  carrier := {f | ∃ (p : Fin (n+1) → ℝ → ℝ) (hp : ∀ i,Local a (p i)),
      (∀ i, MeanZero a (p i)) ∧ (∑ i,wave i (v i) (hp i).toBFn) = f}
  zero_mem' := by
    refine ⟨fun _ => (fun _ => 0),fun _ => Local.zero a,fun _ => by simp [MeanZero],?_⟩
    exact Finset.sum_eq_zero (fun i _ => wave_zero i (v i) a)
  add_mem' := by
    rintro _ _ ⟨p,hp,h₁,rfl⟩ ⟨q,hq,h₂,rfl⟩
    refine ⟨fun i t => p i t+q i t,fun i => (hp i).add (hq i),
      fun i => zeroMean_add (hp i) (hq i) (h₁ i) (h₂ i),?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => wave_add i (v i) (hp i).toBFn (hq i).toBFn
  smul_mem' := by
    rintro c _ ⟨p,hp,h₁,rfl⟩
    refine ⟨fun i t => c*p i t,fun i => (hp i).mul c,
      fun i => zeroMean_mul (h₁ i) c,?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => wave_smul i (v i) (hp i).toBFn c

lemma wave_mem_lifted (i : Fin (n+1)) (v : Fin (n+1) → CSimplex n)
    (hp : Local a p) (h0 : MeanZero a p) :
    wave i (v i) hp.toBFn ∈ lifted a v := by
  let r := fun j => if j=i then (1:ℝ) else 0
  refine ⟨fun j t => r j*p t,fun j => hp.mul (r j),
    fun j => zeroMean_mul h0 (r j),?_⟩
  refine Eq.trans (Finset.sum_congr (s₂:=Finset.univ) rfl
      (fun j _ => wave_smul j (v j) hp.toBFn (r j))) ?_
  simp [r]

lemma free_of_kills (ha : 0 < a) {r : L2Simplex (n+1)}
    (hr : r ∈ (lifted a v)ᗮ)
    (hz : ∀ i, ⟪wave i (v i) (unitBand_local a).toBFn,r⟫ = 0) :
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
  have hs : wave i (v i) hw.toBFn = wave i (v i) hp.toBFn + c • wave i (v i) (unitBand_local a).toBFn :=
    (wave_add i (v i) hp.toBFn ((unitBand_local a).mul c).toBFn).trans
      (congrArg (wave i (v i) hp.toBFn + ·) (wave_smul i (v i) (unitBand_local a).toBFn c))
  rwa [hs,inner_add_left,real_inner_smul_left,hz,mul_zero,add_zero] at he

def normal (a : ℝ) (v : Fin (n+1) → CSimplex n) (W : Set (L2Simplex (n+1))) :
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

lemma finite_complement (ha : 0 < a) (v : Fin (n+1) → CSimplex n)
    {W : Set (L2Simplex (n+1))} (hW : W.Finite) :
    FiniteDimensional ℝ ↥((lifted a v ⊔ normal a v W)ᗮ) := by
  let b := fun i => wave i (v i) (unitBand_local a).toBFn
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
end XorOpenProblems.Weighted
