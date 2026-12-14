module

public import MaynardTaoAnalytic.FockGround

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The resolvent comparison as a one-coordinate multiplier
inequality. It applies to any unit eigenvector, without a positivity
or permutation assumption. -/
open Set
variable {n : ℕ} {T m : ℝ}

def denom (T m x : ℝ) := T - (1-x)*m
def sectionWeight (T m x : ℝ) := √((T-m)/denom T m x)

lemma denom_lower (hm : 0 ≤ m) {x : ℝ} (hx : 0 ≤ x) : T-m ≤ denom T m x := by
  unfold denom;nlinarith

lemma sectionWeight_meas (T m : ℝ) : Measurable (sectionWeight T m) := by
  unfold sectionWeight denom;fun_prop

lemma sectionWeight_le (hm : 0 ≤ m) (ht : m < T) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |sectionWeight T m x| ≤ 1 := by
  have h := denom_lower (T:=T) hm hx.1
  rw [sectionWeight,abs_of_nonneg (sqrt_nonneg _)]
  simpa using Real.sqrt_le_sqrt ((div_le_one (by linarith : 0 < denom T m x)).mpr h)

lemma sectionWeight_sq (hm : 0 ≤ m) (ht : m < T) {x : ℝ} (hx : 0 ≤ x) :
    sectionWeight T m x ^ 2 = (T-m)/denom T m x :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ht.le)
    ((sub_nonneg.mpr ht.le).trans (denom_lower hm hx)))

def testSection (n : ℕ) (hm : 0 ≤ m) (ht : m < T) :=
  mulAxis (Fin.last (n+1)) _ (sectionWeight_meas _ _) (sectionWeight_le hm ht)

lemma testSection_ae (hm : 0 ≤ m) (ht : m < T) (f : L2Simplex (n+2)) :
    (testSection n hm ht f : Vec (n+2) → ℝ) =ᵐ[μSimplex (n+2)]
      fun x => sectionWeight T m (x (Fin.last (n+1))) * f x :=
  MemLp.coeFn_toLp (axis_memLp _ _ (sectionWeight_meas _ _) (sectionWeight_le hm ht) f)

lemma testSection_comm (hm : 0 ≤ m) (ht : m < T) (i : Fin (n+1)) (f : L2Simplex (n+2)) :
    A_op i.castSucc (testSection n hm ht f) = testSection n hm ht (A_op i.castSucc f) := by
  let j := i.castSucc
  apply Lp.ext
  filter_upwards [A_op_ae_eq j (testSection n hm ht f),A_raw_ae_congr j (testSection_ae hm ht f),
    testSection_ae hm ht (A_op j f),A_op_ae_eq j f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  unfold A_raw T_op
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have he : (j.insertNth (α := fun _ => ℝ) s (fun l => x (j.succAbove l))) (Fin.last (n+1)) =
      x (Fin.last (n+1)) := by
    have hj : j.succAbove (Fin.last n) = Fin.last (n+1) := by
      rw [show j = i.castSucc from rfl,Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]
      rfl
    rw [← hj,Fin.insertNth_apply_succAbove]
  unfold onSimplex
  by_cases hx : j.insertNth s (fun l => x (j.succAbove l)) ∈ simplex (n+2) <;> simp [hx,he]

theorem last_section_test {f : L2Simplex (n+2)}
    (he : A_u (fun _ => 1) f = T • f) (hm : m = Mk_val (n+1)) (hm0 : 0 ≤ m) (ht : m < T) :
    let X := testSection n hm0 ht
    let i := Fin.last (n+1)
    (T-m)*‖X f‖^2 + m*coordMass (X f) i ≤ ⟪X f,X (A_op i f)⟫ := by
  intro X i
  have h : T*‖X f‖^2 = ⟪X f,X (A_u (fun _ => 1) f)⟫ := by
    rw [he,map_smul,inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [A_u,sum_apply,one_smul,map_sum,inner_sum] at h
  rw [Fin.sum_univ_castSucc] at h
  have hsum : ∑ j : Fin (n+1),⟪X f,X (A_op j.castSucc f)⟫ ≤
      m * (‖X f‖^2 - coordMass (X f) i) := by
    simp_rw [show ∀ j : Fin (n+1), X (A_op j.castSucc f) = A_op j.castSucc (X f)
      from fun j => (testSection_comm hm0 ht j f).symm,inner_A_op_self]
    have hx := slicing_loss (u:=fun _ : Fin (n+1) => 1) (fun _ => zero_le_one) (X f)
    rw [M_var_any_ones,← hm] at hx
    simpa only [one_mul] using hx
  unfold i at *
  linarith

theorem section_correlation {f : L2Simplex (n+2)}
    (he : A_u (fun _ => 1) f = T • f) (hm : m = Mk_val (n+1)) (hm0 : 0 ≤ m) (ht : m < T) :
    let i := Fin.last (n+1)
    ‖f‖^2 ≤ ∫ x in simplex (n+2), f x * (A_op i f x / denom T m (x i)) := by
  intro i
  let X := testSection n hm0 ht
  have hl : (T-m)*‖X f‖^2 + m*coordMass (X f) i = (T-m)*‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← axis_form,← real_inner_smul_left,← real_inner_smul_left,
      ← inner_add_left,← real_inner_self_eq_norm_sq,← real_inner_smul_left,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (simplex_measurableSet _),testSection_ae hm0 ht f,
      Lp.coeFn_add ((T-m) • X f) (m • axis i (X f)),Lp.coeFn_smul (T-m) (X f),
      Lp.coeFn_smul m (axis i (X f)),axis_ae i (X f),Lp.coeFn_smul (T-m) f] with x hx h₁ h₂ h₃ h₄ h₅ h₆
    change X f x = sectionWeight T m (x i) * f x at h₁
    simp only [Real.inner_apply,h₂,Pi.add_apply,h₃,h₄,h₅,h₆,Pi.smul_apply,smul_eq_mul,h₁]
    have hsq := (eq_div_iff (show denom T m (x i) ≠ 0 from
      (lt_of_lt_of_le (sub_pos.mpr ht) (denom_lower hm0 (hx.1 i))).ne')).mp
        (sectionWeight_sq hm0 ht (hx.1 i))
    unfold denom at hsq
    linear_combination (f x)^2 * hsq
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  rw [← hl,← integral_const_mul]
  refine (last_section_test he hm hm0 ht).trans_eq ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (simplex_measurableSet _),testSection_ae hm0 ht f,
    testSection_ae hm0 ht (A_op i f)] with x hx h₁ h₂
  change X f x = sectionWeight T m (x i) * f x at h₁
  change X (A_op i f) x = sectionWeight T m (x i) * A_op i f x at h₂
  change ⟪X f x,X (A_op i f) x⟫ = _
  rw [Real.inner_apply,h₁,h₂]
  have hh := sectionWeight_sq hm0 ht (hx.1 i)
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination (f x * A_op i f x) * hh

end
end MaynardTaoAnalytic.Fock
