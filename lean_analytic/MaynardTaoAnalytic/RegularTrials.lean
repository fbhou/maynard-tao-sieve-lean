module

public import MaynardTaoAnalytic.MarginalBudget
public import MaynardTaoAnalytic.SectorCross

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded Borel representatives, chosen before any deletion.
They allow pointwise symmetry and repeated integration on the positive
cube, including marginal identities at the endpoints of the fibers. -/

open Set
variable {n : ℕ} {F G : Vec n → ℝ}

structure Regular (F : Vec n → ℝ) : Prop where
  meas : Measurable F
  supp : ∀ x, F x ≠ 0 → x ∈ simplex n
  pos : ∀ x, 0 ≤ F x
  bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, F x ≤ B

def Sym (F : Vec n → ℝ) : Prop :=
  ∀ x, ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ) = F x

structure UnitTrial (F : Vec n → ℝ) : Prop extends Regular F where
  sym : Sym F
  unit : mass F = 1

lemma Regular.trial (h : Regular F) : Trial F := by
  obtain ⟨B,hB,hb⟩ := h.bdd
  refine ⟨h.meas,?_,h.supp⟩
  have hc := integrableOn_const (C:=B^2)
    (show volume (simplex n) ≠ ⊤ from (volume_simplex_lt_top n).ne)
  apply (hc.integrable_indicator (simplex_measurableSet _)).mono'
    (h.meas.pow_const _).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ simplex n
  · rw [indicator_of_mem hx,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h.pos x) (hb x) _
  rw [indicator_of_notMem hx,not_ne_iff.mp (mt (h.supp x) hx)];simp

lemma Regular.zero (n : ℕ) : Regular (fun _ : Vec n => (0:ℝ)) :=
  ⟨measurable_const,fun _ h => (h rfl).elim,fun _ => le_rfl,⟨0,le_rfl,fun _ => le_rfl⟩⟩

lemma Regular.scale (hf : Regular F) {a : ℝ} (ha : 0 ≤ a) : Regular (fun x => a*F x) := by
  obtain ⟨B,hB,hb⟩ := hf.bdd
  exact ⟨measurable_const.mul hf.meas,fun x hx => hf.supp _ (right_ne_zero_of_mul hx),
    fun x => mul_nonneg ha (hf.pos _),⟨a*B,mul_nonneg ha hB,fun x =>
      mul_le_mul_of_nonneg_left (hb _) ha⟩⟩

lemma Regular.finite_sum {ι : Type} {f : ι → Vec n → ℝ} (I : Finset ι)
    (hf : ∀ i ∈ I, Regular (f i)) : Regular (fun x => ∑ i ∈ I,f i x) := by
  have hb : ∀ i,∃ B : ℝ,0 ≤ B ∧ (i ∈ I → ∀ x, f i x ≤ B) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨B,hB,h⟩ := (hf i hi).bdd
      exact ⟨B,hB,fun _ => h⟩
    exact ⟨0,le_rfl,fun h => (hi h).elim⟩
  choose B hB h using hb
  refine ⟨Finset.measurable_fun_sum _ (fun i hi => (hf i hi).meas),fun x hx => ?_,
    fun x => Finset.sum_nonneg fun i hi => (hf i hi).pos x,⟨∑ i ∈ I,B i,
    Finset.sum_nonneg fun _ _ => hB _,fun x => Finset.sum_le_sum fun i hi => h i hi x⟩⟩
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact (hf i hi).supp x hn

lemma UnitTrial.norm (h : UnitTrial F) : ‖h.toRegular.trial.lift‖ = 1 := by
  have he := h.toRegular.trial.norm.trans h.unit
  nlinarith [norm_nonneg h.toRegular.trial.lift]

lemma ground_trial (g : Ground n) : UnitTrial g.raw := by
  have hr : Regular g.raw :=
    ⟨g.meas,fun x hx => by by_contra h;exact hx (g.off x h),g.pos,g.bdd⟩
  have hl : hr.trial.lift = g.v := Lp.ext (hr.trial.ae.trans g.ae.symm)
  refine ⟨hr,g.symm,?_⟩
  rw [mass,← hr.trial.norm,hl,g.unit,one_pow]

abbrev join (s : ℝ) (x : Vec n) := (0:Fin (n+1)).insertNth (α:=fun _ => ℝ) s x

lemma join_cons (s : ℝ) (x : Vec n) : join s x = Fin.cons s x := by
  ext j
  refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
  · simp [join]
  · intro k;rw [join,Fin.insertNth_apply_succAbove];rfl

lemma Sym.insert {F : Vec (n+1) → ℝ} (hf : Sym F) (i : Fin (n+1)) (s : ℝ) (x : Vec n) :
    F (i.insertNth s x) = F (join s x) := by
  rw [join_cons,← Fin.cons_comp_cycleRange]
  exact hf _ _

lemma Sym.extend {F : Vec (n+1) → ℝ} (hf : Sym F) (s : ℝ) (x : Vec n)
    (σ : Equiv.Perm (Fin n)) : F (join s (x ∘ σ)) = F (join s x) := by
  let e := Equiv.Perm.decomposeFin.symm ((0:Fin (n+1)),σ)
  have he : join s (x ∘ σ) = join s x ∘ e := by
    rw [join_cons,join_cons]
    ext j;refine Fin.cases ?_ ?_ j
    · simp [e]
    · intro i;simp [e]
  rw [he,hf]

lemma Sym.two {F : Vec (n+2) → ℝ} (hf : Sym F) (s t : ℝ) (x : Vec n) :
    F (join s (join t x)) = F (join t (join s x)) := by
  let i : Fin (n+2) := (0:Fin (n+1)).succ
  have h : join s (join t x) = i.insertNth t (join s x) := by
    rw [join_cons,join_cons,join_cons]
    ext j
    refine Fin.cases ?_ ?_ j
    · have hh := Fin.insertNth_apply_succAbove (α:=fun _ => ℝ) i t (Fin.cons s x) 0
      have he : i.succAbove 0 = 0 := Fin.succAbove_succ_of_le _ _ le_rfl
      rw [he] at hh
      simpa using hh.symm
    · intro k;refine Fin.cases ?_ ?_ k
      · simp [i]
      · intro l
        have e : i.succAbove l.succ = l.succ.succ := Fin.succAbove_succ_of_lt _ _ (Fin.succ_pos l)
        have h' := Fin.insertNth_apply_succAbove (α:=fun _ => ℝ) i t (Fin.cons s x) l.succ
        rw [e] at h';simpa using h'.symm
  rw [h,hf.insert]

lemma Regular.int_on (hf : Regular F) {α : Type} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {g : α → Vec n} (hg : Measurable g) :
    IntegrableOn (fun t => F (g t)) s μ := by
  obtain ⟨B,_,hB⟩ := hf.bdd
  refine (integrableOn_const (C:=B) hs).mono' (hf.meas.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf.pos _)]
  exact hB _

end
end MaynardTaoAnalytic.Rates
