module

public import MaynardTaoAnalytic.CountLevels

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The bilinear form is superposed in the first variable and
monotone in the second for nonnegative representatives. -/
open Finset
variable {n : ℕ} {F G H : Vec (n+1) → ℝ} {ι : Type} {I : Finset ι}

lemma form_scale_left (F G : Vec (n+1) → ℝ) (a : ℝ) :
    form (fun x => a*F x) G = a * form F G := by
  simp only [form,Finset.mul_sum,mul_assoc,integral_const_mul]

lemma form_scale_right (F G : Vec (n+1) → ℝ) (a : ℝ) :
    form F (fun x => a*G x) = a * form F G := by
  unfold form
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [line_factor,mul_left_comm (F _) a,integral_const_mul]

lemma form_sum_left {P : ι → Vec (n+1) → ℝ} (hp : ∀ i ∈ I, Regular (P i)) (hg : Regular G) :
    form (fun x => ∑ i ∈ I,P i x) G = ∑ i ∈ I,form (P i) G := by
  unfold form
  rw [Finset.sum_comm (s:=I)]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ (fun i hi => (hp i hi).trial.mixed_int hg.trial j)

lemma form_sum_right {P : ι → Vec (n+1) → ℝ} (hf : Regular F) (hp : ∀ i ∈ I, Regular (P i)) :
    form F (fun x => ∑ i ∈ I,P i x) = ∑ i ∈ I,form F (P i) := by
  rw [hf.trial.form_symm (Regular.finite_sum I hp).trial,form_sum_left hp hf]
  exact sum_congr rfl fun i hi => (hp i hi).trial.form_symm hf.trial

lemma line_mono (hg : Regular G) (hh : Regular H) (hle : ∀ x, G x ≤ H x)
    (i : Fin (n+1)) (x : Vec (n+1)) : line i G x ≤ line i H x := by
  rw [hg.line_full,hh.line_full]
  have hm : Measurable (fun t => Function.update x i t) := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst j;simp only [Function.update_self];exact measurable_id
    · simp only [Function.update_of_ne h];exact measurable_const
  exact integral_mono (hg.int_on isCompact_Icc.measure_lt_top.ne hm)
    (hh.int_on isCompact_Icc.measure_lt_top.ne hm) (fun t => hle _)

lemma form_nonneg (hf : Regular F) (hg : Regular G) : 0 ≤ form F G :=
  sum_nonneg fun i _ => integral_nonneg fun x => mul_nonneg (hf.pos _) (line_nonneg hg i x)

lemma short_row {m : ℕ} (hf : Regular F) (hg : Regular G) (e : Fin m ↪ Fin (n+1))
    {H : Fin m → Vec (n+1) → ℝ} (hh : ∀ j, Regular (H j)) (hle : ∀ j x,H j x ≤ G x) :
    (∑ j,∫ x,F x * line (e j) (H j) x) ≤ form F G := by
  refine le_trans (b:=∑ j, ∫ x,F x*line (e j) G x) ?_ ?_
  · exact sum_le_sum fun j _ => integral_mono (hf.trial.mixed_int (hh j).trial _)
      (hf.trial.mixed_int hg.trial _) fun x =>
        mul_le_mul_of_nonneg_left (line_mono (hh j) hg (hle j) _ x) (hf.pos x)
  · let a := fun i => ∫ x,F x * line i G x
    have hp (i) : 0 ≤ a i := integral_nonneg fun x => mul_nonneg (hf.pos _) (line_nonneg hg i x)
    have ha := sum_le_univ_sum_of_nonneg (s:=univ.map e) hp
    rw [sum_map] at ha
    exact ha

end
end MaynardTaoAnalytic.Rates
