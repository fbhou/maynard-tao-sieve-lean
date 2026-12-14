module

public import MaynardTaoAnalytic.WindowEval

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite error bound, expressed entirely in terms of increments,
the old marginal and the free cutoff parameter K. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D K d b r j : ℝ} {F : Vec (n+1) → ℝ}

def remainder (K r j x : ℝ) :=
  (4+log (1+K))/K + r*(1+1/K) + 2*x*(K+1) + 4*log K*midLoss K r j

lemma out_int (hf : Fit 1 F) (B d : ℝ) (hm : 0 < m) (hd : 0 < D) (hr : 0 < r) :
    IntegrableOn (outFn m D B d F) (Icc r 1) :=
  minusInt ((hf.outer_bdd B (shape_fn hm hd)).intervalInt r 1)
    ((hf.budget_int hm hd hr).integrable.const_mul _)

lemma Model.out_bound (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D)
    (hb : 0 < B) (hd' : 0 < d) (hk : 1 ≤ K) (hu : hi m D K ≤ 1) :
    (1-excess T D (J B F))/B - (1+excess T D (J B F))*(1+1/K)/m -
      2*(d/D)*(K+1)/m ≤ ∫ y in Icc (lo m D K) 1,outFn m D B d F y := by
  have hk0 : 0 < K := by linarith
  have ht : T = m+D := by linarith
  have hl := lo_pos hm0 hd0 hk0
  have hl1 := (lo_hi hm0 hd0 hk).trans hu
  have h₁ := hf.outer_lower hm hd hm0 hd0 hb ⟨hl.le,hl1⟩
  rw [show m*lo m D K/D = 1/K by unfold lo;field_simp] at h₁
  have h₂ := hf.budget_bound hm0 hd0 ht hl hl1
  unfold outFn
  rw [integral_sub ((hf.toFit.outer_bdd B (shape_fn hm0 hd0)).intervalInt _ _)
    ((hf.toFit.budget_int hm0 hd0 hl).integrable.const_mul _),integral_const_mul]
  refine sub_le_sub h₁ ((mul_le_mul_of_nonneg_left h₂ hd'.le).trans ?_)
  have h₃ : 1/(T*D) ≤ 1/(m*D) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (2*(1/(m^2*lo m D K)))) (mul_le_mul_of_nonneg_left h₃
      (by norm_num : (0:ℝ) ≤ 2))) hd'.le).trans_eq (by unfold lo;field_simp)

lemma window_arith (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) (hk : 1 ≤ K)
    (hh : (log (D/d)-log K)/T - 2/(m*K) +
       ((1-r)/B-(1+r)*(1+1/K)/m-2*(d/D)*(K+1)/m) +
       (midVal K - 4*log K*midLoss K r j)/m ≤ 1/b) :
    log (D/d) ≤ T*(1/b-1/B)+T/B*r+T/m*remainder K r j (d/D) := by
  have ht0 : 0 < T := by linarith
  have hx : log K/T ≤ log K/m :=
    div_le_div_of_nonneg_left (log_nonneg hk) hm (by linarith)
  have he : log (D/d)/T + (1-r)/B - remainder K r j (d/D)/m ≤ 1/b := by
    have h₁ := div_le_div_of_nonneg_right (midVal_le_error hk) hm.le
    unfold remainder
    simp only [div_eq_mul_inv,mul_inv_rev] at *
    linarith only [hh,h₁,hx]
  have h₁ : log (D/d)/T ≤ 1/b - (1-r)/B + remainder K r j (d/D)/m := by linarith
  exact ((div_le_iff₀ ht0).mp h₁).trans_eq (by ring)

theorem Model.window_cost (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 < B) (hm : m = M_var_any a) (hd : D = T-m)
    (hm0 : 0 < m) (hd0 : 0 < D) (hd' : 0 < d) (hk : 1 ≤ K) (hu : hi m D K ≤ 1)
    (hb0 : 0 < b) (hM : M_var (Fin.snoc (Fin.snoc a B) b) ≤ T+d) :
    log (D/d) ≤ T*(1/b-1/B) + T/B*excess T D (J B F) +
      T/m * remainder K (excess T D (J B F)) (J B F/m^2) (d/D) := by
  have ht0 : 0 < T := by linarith
  have hk0 : 0 < K := by linarith
  have hl := lo_pos hm0 hd0 hk0
  let E := midLoss K (excess T D (J B F)) (J B F/m^2)
  obtain ⟨hi₁,hi₂⟩ := assemble_int hl.le (lo_hi hm0 hd0 hk) hu
    (inner_int ht0 hd' D _) (out_int hf.toFit B d hm0 hd0 hl) (mid_int hm0 hd0 hl _ E)
  have h := hf.split_dual hb.le hb0 hM (pick_fn ht0 hd' hm0 hl (hi m D K))
    (v:=profileChoice m D (lo m D K)) (profileChoice_fn hm0 hd0 _) hi₁
    (fun _ hy => hf.assembled_gain ht hb hm hd hm0 hd0 hd' hk rfl rfl hy)
  rw [hi₂,middle_int hm0 hd0 hk] at h
  have ht' : T = m+D := by linarith
  exact window_arith hm0 hd0 ht' hk ((add_le_add
    (add_le_add (inner_lower hm0 hd0 ht' hd' hk0) (hf.out_bound hm hd hm0 hd0 hb hd' hk hu))
    le_rfl).trans h)

end
end MaynardTaoAnalytic.Relative

