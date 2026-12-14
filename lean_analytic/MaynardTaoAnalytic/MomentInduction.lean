module

public import MaynardTaoAnalytic.TupleSum

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A scalar absorption lemma and induction on the joint moments.
The induction uses ordinary integer powers. -/
open Finset
variable {n : ℕ} {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q H : ℝ}

def factor (K H : ℝ) := 2*(K*H + (K+4*K^2)^2)

private lemma absorb {M K H ε U Y B C D : ℝ}
    (hk : 0 < K) (hm : 4*K^2 ≤ M) (hu : 0 ≤ U) (hc : 0 ≤ C) (hd : M*ε ≤ H)
    (hy : M*Y ≤ K*(ε*U+B+C)) (hout : D ≤ M*B+K*C)
    (hb : ∀ t : ℝ, 2*t*B ≤ U+t^2*Y) (hx : ∀ t : ℝ, 2*t*C ≤ t^2*Y+D) :
    M^2*Y ≤ factor K H * U := by
  have hm0 := lt_of_lt_of_le (by positivity : 0 < 4*K^2) hm
  let A := K+4*K^2
  have ha : 0 < A := by unfold A;positivity
  have h₁ : 4*K*C ≤ M*Y+16*K^2*B := by
    have he := hx (M/(4*K))
    field_simp at he
    apply le_of_mul_le_mul_left _ hm0
    linarith [mul_le_mul_of_nonneg_left hout (sq_nonneg K),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ K*C by positivity)]
  have h₂ : 4*M*A*B ≤ 4*A^2*U + M^2*Y := by
    have he := hb (M/(2*A))
    field_simp at he
    linarith
  have h₃ : 3*M*Y ≤ 4*K*ε*U + 4*A*B := by unfold A;linarith
  change _ ≤ 2*(K*H+A^2)*U
  linarith [mul_le_mul_of_nonneg_left h₃ hm0.le, mul_le_mul_of_nonneg_right hd
    (show 0 ≤ K*U by positivity)]

structure EigenWindow (H : ℝ) (u : Fin (n+1) → ℝ) (f : L2Simplex (n+1)) (q : ℝ) : Prop where
  nonneg : ∀ i,0 ≤ u i
  upper : ∀ i,u i ≤ 1
  unit : ‖f‖ = 1
  eigen : A_u u f = q • f
  threshold : 2 ≤ M_var u
  budget : ∑ i, weightMass (M_var u+1) (u i) ≤ 100
  size : 0 ≤ H
  near : M_var u * (M_var u - q) ≤ H

lemma EigenWindow.le (h : EigenWindow H u f q) : q ≤ M_var u := by
  have hh := inner_A_u_le_M_var u f
  rw [eigen_energy h.eigen h.unit,h.unit,one_pow,mul_one] at hh
  exact hh

lemma EigenWindow.small (h : EigenWindow H u f q) : M_var u-q ≤ H :=
  le_trans (le_mul_of_one_le_left (sub_nonneg.mpr h.le) (by linarith [h.threshold])) h.near

theorem moment_step (h : EigenWindow H u f q) (p : ℕ)
    (ht : 4*stepConstant p H ^ 2 ≤ M_var u) :
    M_var u^2 * moment (p+1) f ≤ factor (stepConstant p H) H * moment p f := by
  have hk := step_nonneg p h.size
  have h₁ := joint_weighted h.nonneg h.upper h.eigen h.le h.threshold h.budget h.size h.small p
  have h₂ := output_bound h.nonneg h.eigen h.le p
  have hl : lip p ≤ stepConstant p H := by
    have h₃ := lip_pos p
    have h₄ := h.size
    unfold stepConstant
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  exact absorb (by linarith : 0 < stepConstant p H) ht (moment_pos _ _)
    (cost_pos h.nonneg _ _) h.near h₁ (h₂.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hl (cost_pos h.nonneg _ _)) _))
      (fun t => slack_young p t f) (fun t => cost_young h.nonneg h.upper p t f)

def limitSize (H : ℝ) : ℕ → ℝ
  | 0 => 2
  | p+1 => max (limitSize H p) (4*stepConstant p H ^ 2)

def momentConstant (H : ℝ) : ℕ → ℝ
  | 0 => 1
  | p+1 => factor (stepConstant p H) H * momentConstant H p

lemma momentConstant_pos (hH : 0 ≤ H) (p : ℕ) : 0 < momentConstant H p := by
  induction p with
  | zero => exact zero_lt_one
  | succ p ih =>
    have hk : 0 < stepConstant p H := lt_of_lt_of_le zero_lt_one (step_nonneg _ hH)
    rw [momentConstant,factor]
    positivity

/-- Every fixed joint moment has a dimension-free constant, uniform
in all eigenvectors within H/M of the norm. -/
theorem joint_moment (h : EigenWindow H u f q) (p : ℕ)
    (ht : limitSize H p ≤ M_var u) :
    M_var u^(2*p)*moment p f ≤ momentConstant H p := by
  induction p with
  | zero => simp [moment_zero,h.unit,momentConstant]
  | succ p ih =>
    rw [limitSize,max_le_iff] at ht
    have h₁ := moment_step h p ht.2
    have h₂ := ih ht.1
    have hk := step_nonneg p h.size
    have hh := h.size
    have hk' : 0 ≤ factor (stepConstant p H) H := by
      have hkn : 0 ≤ stepConstant p H := by linarith
      unfold factor;positivity
    rw [momentConstant,show 2*(p+1) = 2*p+2 by omega,pow_add]
    linarith [mul_le_mul_of_nonneg_left h₁ (pow_nonneg (M_var_nonneg u) (2*p)),
      mul_le_mul_of_nonneg_left h₂ hk']

def axisSum (j : ℕ) (x : Vec n) := ∑ i,x i ^ j

lemma axis_power {j : ℕ} (hj : 2 ≤ j) {x : Vec n} (hx : x ∈ simplex n) :
    axisSum j x ≤ (√(W x))^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have he := (W_test.range x hx).1
  have ha (i : Fin n) (_ : i ∈ univ) :
      x i^(2+k) ≤ x i^2 * (√(W x))^k := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.1 i)
      (le_sqrt_of_sq_le ((coord_sq i x).trans (z_W x))) k) (sq_nonneg _)
  refine le_trans (sum_le_sum ha) ?_
  rw [← sum_mul,pow_add,Real.sq_sqrt he]
  exact mul_le_mul_of_nonneg_right (z_W x) (by positivity)

lemma axisSum_test {j : ℕ} (hj : 2 ≤ j) : Test (@axisSum n j) := by
  refine ⟨by unfold axisSum;fun_prop,fun x hx => ?_⟩
  exact ⟨sum_nonneg fun i _ => pow_nonneg (hx.1 i) _,
    (axis_power hj hx).trans ((W_test.sqrt.pow j).range x hx).2⟩

/-- Squared-coordinate moments, slack moments and the sum of
individual coordinate moments. The middle exponent j/2 is expressed as
the j-th power of the nonnegative square root. -/
theorem coordinate_moments (h : EigenWindow H u f q) {j : ℕ} (hj : 2 ≤ j)
    (ht : limitSize H j ≤ M_var u) :
    M_var u ^ j * (E f (fun x => slack x^j) + E f (axisSum j) +
      E f (fun x => (√(z x))^j)) ≤ 3 * (1 + momentConstant H j) := by
  have h₁ := (slack_test.pow j).mono f (W_test.sqrt.pow j)
    (fun x hx => pow_le_pow_left₀ (slack_test.range x hx).1 (le_sqrt_of_sq_le (sq_slack x)) j)
  have h₂ := (axisSum_test hj).mono f (W_test.sqrt.pow j) (fun _ hx => axis_power hj hx)
  have h₃ := (z_test.sqrt.pow j).mono f (W_test.sqrt.pow j) (fun x hx =>
    pow_le_pow_left₀ (sqrt_nonneg _) (Real.sqrt_le_sqrt (z_W x)) _)
  have hn : M_var u ^ j * E f (fun x => (√(W x))^j) ≤ 1 + momentConstant H j := by
    have hI : (∫ x, (f x)^2 ∂μSimplex (n+1)) = 1 := by
      have he := moment_zero f
      simp only [moment,E,pow_zero,one_mul,h.unit,one_pow] at he
      exact he
    refine le_trans (b:=1+M_var u^(2*j)*moment j f) ?_ (add_le_add_right (joint_moment h j ht) _)
    conv_rhs => lhs;rw [← hI]
    have hi := (Lp.memLp f).integrable_sq
    have hv := (W_test.pow j).ev_int f
    rw [E,moment,E,← integral_const_mul,← integral_const_mul,
      ← integral_add hi (hv.const_mul _)]
    refine integral_mono_ae (((W_test.sqrt.pow j).ev_int f).const_mul _)
      (hi.add (hv.const_mul _)) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    have hw : 0 ≤ W x := (W_test.range x hx).1
    have hs : (M_var u ^ j * (√(W x))^j)^2 = M_var u^(2*j)*W x^j := by
      rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j 2,pow_mul (√(W x)),Real.sq_sqrt hw]
    have ha : M_var u^j * (√(W x))^j ≤ 1 + M_var u^(2*j)*W x^j := by
      nlinarith [sq_nonneg (M_var u^j*(√(W x))^j-1/2)]
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (f x))]
  have hp := pow_nonneg (M_var_nonneg u) j
  linarith [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_left h₃ hp]

end
end MaynardTaoAnalytic.Moments
