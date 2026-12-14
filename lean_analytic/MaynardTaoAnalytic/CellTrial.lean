module

public import MaynardTaoAnalytic.FockGround

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Unrestricted line integrals of zero-extended simplex trials.
The ambient notation also covers slices of dimension zero. -/
variable {n : ℕ} {F G : Vec n → ℝ}

def line (i : Fin n) (F : Vec n → ℝ) (x : Vec n) :=
  ∫ t : ℝ, F (Function.update x i t)

def energy (i : Fin n) (F : Vec n → ℝ) := ∫ x, F x * line i F x

structure Trial (F : Vec n → ℝ) : Prop where
  meas : Measurable F
  sq : Integrable (fun x => F x ^ 2) volume
  supp : ∀ x, F x ≠ 0 → x ∈ simplex n

lemma trial_ext (f : L2Simplex n) : Trial (onSimplex n f) := by
  refine ⟨(Lp.stronglyMeasurable f).measurable.indicator (simplex_measurableSet n),
    L2Simplex.integrable_sq_onSimplex f,fun x hx => ?_⟩
  by_contra h;exact hx (Set.indicator_of_notMem h _)

lemma Trial.extended (h : Trial F) : onSimplex n F = F := by
  ext x
  by_cases hx : x ∈ simplex n
  · rw [onSimplex,Set.indicator_of_mem hx]
  rw [onSimplex,Set.indicator_of_notMem hx]
  exact (not_ne_iff.mp (mt (h.supp x) hx)).symm

lemma Trial.cut (h : Trial F) {s : Set (Vec n)} (hs : MeasurableSet s) :
    Trial (s.indicator F) := by
  refine ⟨h.meas.indicator hs,?_,fun x hx => h.supp _ ?_⟩
  · convert h.sq.indicator hs using 1
    ext x;by_cases hx : x ∈ s <;> simp [hx]
  · by_cases he : x ∈ s
    · rwa [Set.indicator_of_mem he] at hx
    · exact (hx (Set.indicator_of_notMem he _)).elim

lemma Trial.mem (h : Trial F) : MemLp F 2 (μSimplex n) :=
  (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr h.sq.integrableOn

def Trial.lift (h : Trial F) : L2Simplex n := h.mem.toLp F

lemma Trial.ae (h : Trial F) : (h.lift : Vec n → ℝ) =ᵐ[μSimplex n] F := MemLp.coeFn_toLp h.mem

lemma Trial.norm (h : Trial F) : ‖h.lift‖^2 = ∫ x, F x ^ 2 := by
  rw [← L2Simplex.I_func_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp h.ae] with x hx
  by_cases hm : x ∈ simplex n
  · rw [onSimplex,Set.indicator_of_mem hm,hx hm]
  · have hz : F x = 0 := not_ne_iff.mp (mt (h.supp x) hm)
    rw [onSimplex,Set.indicator_of_notMem hm,hz]

lemma Trial.raw {F : Vec (n+1) → ℝ} (h : Trial F) (i : Fin (n+1)) :
    line i F = A_raw i F := by
  ext x
  rw [line,A_raw,T_op,h.extended]
  congr 1;ext t
  exact congrArg F (Fin.insertNth_removeNth (α:=fun _ => ℝ) i t x).symm

lemma Trial.axis_ae {F : Vec (n+1) → ℝ} (h : Trial F) (i : Fin (n+1)) :
    (A_op i h.lift : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] line i F := by
  rw [h.raw]
  exact (A_op_ae_eq i h.lift).trans (A_raw_ae_congr i h.ae)

lemma Trial.mixed_int (h : Trial F) (g : Trial G) (i : Fin n) :
    Integrable (fun x => F x * line i G x) volume := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have he : (fun x => F x * line i G x) =
        (simplex (n+1)).indicator (fun x => F x * line i G x) := by
      ext x;by_cases hx : x ∈ simplex (n+1)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,not_ne_iff.mp (mt (h.supp x) hx),zero_mul]
    rw [he,integrable_indicator_iff (simplex_measurableSet _)]
    exact (h.mem.integrable_mul (Lp.memLp (A_op i g.lift))).congr
      ((EventuallyEq.rfl.mul (g.axis_ae i)))

lemma Trial.energy_eq {F : Vec (n+1) → ℝ} (h : Trial F) (i : Fin (n+1)) :
    energy i F = ⟪h.lift,A_op i h.lift⟫ := by
  rw [energy,L2.inner_def,← integral_indicator (simplex_measurableSet _)]
  apply integral_congr_ae
  have he := (ae_restrict_iff' (simplex_measurableSet _)).mp (h.axis_ae i)
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp h.ae,he] with x hx hy
  by_cases hm : x ∈ simplex (n+1)
  · rw [Set.indicator_of_mem hm,Real.inner_apply,hx hm,hy hm]
  · rw [Set.indicator_of_notMem hm,not_ne_iff.mp (mt (h.supp x) hm),zero_mul]

lemma Trial.total (h : Trial F) : ∑ i, energy i F ≤ Mk_val n * ∫ x, F x^2 := by
  cases n with
  | zero => simp [Mk_val]
  | succ n =>
    have hh := inner_A_u_le_M_var (fun _ => 1) h.lift
    simp only [inner_A_u_self,one_mul,← inner_A_op_self,h.norm] at hh
    simp_rw [h.energy_eq]
    exact hh

end
end MaynardTaoAnalytic.Empirical
