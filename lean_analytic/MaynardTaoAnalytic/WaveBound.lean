module

public import MaynardTaoAnalytic.IntegratedFamily

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The norm of an integrated family from its Gram form. A
uniform pointwise bound is sufficient for the error family. -/
open Set Relative

variable {v : ℝ → Ternary} {f : Unary} {h : Ternary}

lemma gram_symmetric (v : ℝ → Ternary) (s t : ℝ) :
    gramForm v s t = gramForm v t s := prod3_comm _ _

lemma gram_test_of_squares (hv : R4 v) {A : ℝ}
    (hb : ∀ t ∈ Icc (0:ℝ) 1,square3 (v t) ≤ A^2*cost t) :
    UpperTest (gramForm v) ((A^2)^2) := by
  intro g hg _ hh
  rw [← sheet_const ((A^2)^2)]
  refine sheet_open hg (r2_const _) ?_
  intro s hs t ht
  have hu := Ioo_subset_Icc_self hs
  have hw := Ioo_subset_Icc_self ht
  have h₀ := prod3_cs (hv.slice s) (hv.slice t)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs,mul_pow,length3_sq,length3_sq] at h₁
  have h₂ := mul_le_mul (hb _ hu) (hb _ hw) (square3_nn _) (mul_nonneg (sq_nonneg _) (cost_nn hu))
  apply le_of_mul_le_mul_right _ (cost_pos ht)
  apply le_of_mul_le_mul_right _ (cost_pos hs)
  rw [mul_right_comm (g s t),mul_right_comm ((A^2)^2)]
  exact (hh _ hs _ ht).trans (h₁.trans (h₂.trans_eq (by ring)))

lemma sweep_bound (hv : R4 v) (hf : R1 f) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ t ∈ Icc (0:ℝ) 1,square3 (v t) ≤ A^2*cost t) :
    length3 (sweep v f) ≤ A*length1 f := by
  apply len3_bound (mul_nonneg ha (length1_nn _))
  rw [sweep_square hv hf,mul_pow,length1_sq]
  exact (le_abs_self _).trans ((gram_test_of_squares hv hb).pair (sq_nonneg _)
    (gramForm_reg hv) (gram_symmetric v) hf)

lemma polynomial_wave (hf : R1 f) :
    length3 (sweep (rest small) f) ≤ 566/1000*length1 f := by
  apply len3_bound (mul_nonneg (by norm_num) (length1_nn _))
  rw [sweep_square (v:=rest small) (rest_reg small_reg) hf,mul_pow,length1_sq]
  change pairing (measurePair small) f ≤ _
  exact ((le_abs_self _).trans (Gram.polynomial_gram hf)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (work_nn _))

lemma sweep_difference {q : Binary} (hq : Profile q) (hf : R1 f) :
    sweep (rest q) f = sweep (rest small) f + sweep (deltaWave q) f := by
  funext x y z
  have hi (q : Binary) (hp : R2 q) : IntegrableOn (fun t => f t*rest q t x y z) (Icc 0 1) := by
    apply R1.int
    exact fun ht => (hf ht).mul (rest_reg hp ht (BFn.const _) (BFn.const _) (BFn.const _))
  simp only [sweep,Pi.add_apply,deltaWave,mul_sub]
  rw [integral_sub (hi q hq.reg) (hi small small_reg)]
  ring

theorem Profile.wave_pair {q : Binary} (hq : Profile q) (hf : R1 f) (hh : R3 h) :
    |prod3 h (sweep (rest q) f)| ≤ 567/1000 * length1 f*length3 h := by
  have hp : R3 (sweep (rest small) f) :=
    fun hx hy hz => sweep_reg (v:=rest small) (rest_reg small_reg) hf hx hy hz
  have he : R3 (sweep (deltaWave q) f) :=
    fun hx hy hz => sweep_reg (v:=deltaWave q) (delta_reg hq.reg) hf hx hy hz
  have hu := sweep_bound (v:=deltaWave q) (delta_reg hq.reg) hf
    (by norm_num : (0:ℝ) ≤ 1/1000) (fun _ ht => hq.wave_integral ht)
  rw [sweep_difference hq hf,prod3_add hh hp he]
  refine (abs_add_le _ _).trans ?_
  linarith only [prod3_cs hh hp,prod3_cs hh he,mul_le_mul_of_nonneg_left hu (length3_nn h),
    mul_le_mul_of_nonneg_left (polynomial_wave hf) (length3_nn h)]

end
end MaynardTaoAnalytic.Quartic

