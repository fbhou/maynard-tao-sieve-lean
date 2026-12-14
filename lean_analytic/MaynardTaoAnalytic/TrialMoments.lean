module

public import MaynardTaoAnalytic.EigenLocalization
public import MaynardTaoAnalytic.CellPartition

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A near-eigenvector estimate for two moments. The bound has no
constant depending on dimension. This allows truncations on fixed
coordinate intervals throughout a chain of marginalizations. -/

open Finset
variable {n : ℕ} {f : L2Simplex (n+1)} {u : Fin (n+1) → ℝ}

lemma all_axis_loss (hu : ∀ i, 0 ≤ u i) (f : L2Simplex (n+1)) :
    M_var u * secondMoment f ≤ M_var u * (‖f‖^2 - slackMass f) -
      ⟪f,A_u u f⟫ + fiberEnergy u f := by
  have hi (i : Fin (n+1)) :
      M_var u * ‖axis i f‖^2 ≤ M_var u * coordMass f i - ⟪axis i f,A_u u f⟫ +
        u i * ⟪axis i f,A_op i f⟫ := by
    have h := slice_away hu i (rootAxis i f)
    have hh : ⟪rootAxis i f,A_u u (rootAxis i f)⟫ - u i * J_func i (rootAxis i f) =
        ⟪axis i f,A_u u f⟫ - u i * ⟪axis i f,A_op i f⟫ := by
      rw [inner_A_u_self]
      simp only [A_u,sum_apply,smul_apply,inner_sum,inner_smul_right]
      rw [← sum_erase_eq_sub (mem_univ i),← sum_erase_eq_sub (mem_univ i)]
      refine sum_congr rfl fun j hj => ?_
      rw [← inner_A_op_self,rootAxis_comm (mem_erase.mp hj).1.symm,rootAxis_form]
    rw [hh,coord_rootAxis,← real_inner_self_eq_norm_sq,rootAxis_form,axis_form] at h
    linarith
  have h := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,
    ← sum_inner,eq_sub_of_add_eq (coord_add_slack f)] at h
  have hD : fiberEnergy u f =
      ⟪slackVector f,A_u u f⟫ + ∑ i,u i * ⟪axis i f,A_op i f⟫ := by
    simp only [fiberEnergy,fiber_norm_identity,mul_add,sum_add_distrib,A_u,
      sum_apply,smul_apply,inner_sum,inner_smul_right]
  rw [hD,slackVector,inner_sub_left,groupAxis,LinearMap.sum_apply,secondMoment]
  linarith

lemma slack_residual (f : L2Simplex (n+1)) (u : Fin (n+1) → ℝ) :
    ⟪slackVector f,A_u u f⟫ - M_var u * slackMass f ≤
      ‖f‖ * ‖A_u u f-M_var u • f‖ := by
  have hsl : ‖slackVector f‖ ≤ ‖f‖ := by
    rw [slackVector]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_restrict_mem (simplex_measurableSet _),
      Lp.coeFn_sub f (groupAxis univ f), groupAxis_ae univ f] with x hx he hg
    simp only [he,Pi.sub_apply,hg,Real.norm_eq_abs,← one_sub_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _
      (sum_nonneg fun i _ => hx.1 i))
  rw [← slack_form,← inner_smul_right,← inner_sub_right]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsl (norm_nonneg _))

lemma moment_cross (hu : ∀ i,0 ≤ u i) (hu1 : ∀ i,u i ≤ 1) (f : L2Simplex (n+1)) :
    2*M_var u * (fiberEnergy u f - ⟪slackVector f,A_u u f⟫) ≤
      M_var u^2 * secondMoment f + fiberEnergy u f := by
  have hd : fiberEnergy u f =
      ⟪slackVector f,A_u u f⟫ + ∑ i,u i * ⟪axis i f,A_op i f⟫ := by
    simp only [fiberEnergy,fiber_norm_identity,mul_add,sum_add_distrib,A_u,
      sum_apply,smul_apply,inner_sum,inner_smul_right]
  rw [← eq_sub_of_add_eq (by rw [add_comm];exact hd.symm :
    (∑ i,u i * ⟪axis i f,A_op i f⟫) + ⟪slackVector f,A_u u f⟫ = fiberEnergy u f)]
  rw [secondMoment,fiberEnergy,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := sq_nonneg ‖M_var u • axis i f - A_op i f‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_of_nonneg (M_var_nonneg _)] at h
  have h' := mul_le_of_le_one_left (mul_nonneg (sq_nonneg (M_var u)) (sq_nonneg ‖axis i f‖)) (hu1 i)
  linarith [mul_nonneg (hu i) h]

private lemma two_moment_arithmetic {Z D S V M Q : ℝ}
    (hm : 4 ≤ M) (hd : M-Q ≤ 1/M) (hs : M*S ≤ 24)
    (hr : V - M*S ≤ 1/M)
    (hz : M*Z ≤ M*(1-S)-Q+D)
    (hc : 2*M*(D-V) ≤ M^2*Z + D) :
    D ≤ 40 ∧ M^2*Z ≤ 44 := by
  have hm0 : 0 < M := by linarith
  rw [le_div_iff₀ hm0] at hd hr
  have h₁ : M^2*Z ≤ 1+M*(D-M*S) := by
    linarith [mul_le_mul_of_nonneg_left hz hm0.le]
  have h₂ : M*(D-M*S) ≤ D+3 := by linarith
  have hu : D ≤ 40 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left hs hm0.le,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ D-24 by linarith)]
  exact ⟨hu,by linarith⟩

/-- A residual of order 1/M suffices for a quadratic coordinate moment.
The sum bound is allowed on a slightly larger energy scale. -/
theorem near_second_moment (hu : ∀ i,0 ≤ u i) (hu1 : ∀ i,u i ≤ 1)
    (hf : ‖f‖ = 1) (hm : 4 ≤ M_var u)
    (hd : M_var u - ⟪f,A_u u f⟫ ≤ 1/(2*M_var u^3))
    (hs : M_var u * slackMass f ≤ 24) :
    fiberEnergy u f ≤ 40 ∧ M_var u ^ 2 * secondMoment f ≤ 44 := by
  let m := M_var u
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have h₁ := L2Simplex.norm_sub_eigen_sq u f
  rw [hf,one_pow,mul_one] at h₁
  have hres : ‖A_u u f - M_var u • f‖ ≤ 1/m := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h₁.trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*M_var u by linarith)) ?_
    change 2*m*(1/(2*m^3)) ≤ _
    field_simp;exact le_rfl
  have hd' : M_var u - ⟪f,A_u u f⟫ ≤ 1/M_var u := by
    refine hd.trans (one_div_le_one_div_of_le (by linarith) ?_)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ M_var u^2 by nlinarith)
      (show 0 ≤ M_var u by linarith)]
  have hr := slack_residual f u
  rw [hf,one_mul] at hr
  have hz := all_axis_loss hu f
  rw [hf,one_pow] at hz
  exact two_moment_arithmetic hm hd' hs (hr.trans hres) hz (moment_cross hu hu1 f)

abbrev ones (n : ℕ) := fun _ : Fin n => (1:ℝ)
def quotient {n : ℕ} (f : L2Simplex (n+1)) : ℝ := ⟪f,A_u (ones (n+1)) f⟫

theorem unweighted_moment {L : ℝ} (hl : 16 ≤ L)
    (hn : ((n+1:ℕ):ℝ) ≤ exp L) (hf : ‖f‖ = 1)
    (hq : L-3 ≤ quotient f)
    (hd : Mk_val (n+1)-quotient f ≤ 1/(16*L^3)) :
    L^2 * secondMoment f ≤ 176 := by
  let M := Mk_val (n+1)
  have hl0 : 0 < L := by linarith
  have hmass : ∑ i, weightMass (L+1) (ones (n+1) i) ≤ 100 := by
    simp only [ones,weightMass,zero_lt_one,ite_true,div_one,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le) ?_
    rw [← exp_add,show L + -(L+1) = -1 by ring]
    linarith [exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
  have hu (i) : 0 ≤ ones (n+1) i := zero_le_one
  have hu1 (i) : ones (n+1) i ≤ 1 := le_rfl
  have htop := slack_upper (by linarith : 2 ≤ L) hu hu1 hmass
  have hM : M ≤ L+9 := by
    refine M_var_le_of_bound hu (by linarith) fun g => (htop g).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (slackMass_nonneg g) (by norm_num))) (by linarith)
  have hqM : quotient f ≤ M := by
    have h := inner_A_u_le_M_var (ones (n+1)) f
    rw [hf,one_pow,mul_one] at h
    exact h
  have hs : M * slackMass f ≤ 24 := by
    have h := htop f
    rw [hf,one_pow] at h
    unfold quotient at hq
    linarith [mul_le_mul_of_nonneg_right hM (slackMass_nonneg f)]
  have hd' : M - quotient f ≤ 1/(2*M^3) := by
    have hm0 : 0 < M := by linarith
    refine hd.trans (one_div_le_one_div_of_le (by positivity) ?_)
    linarith [pow_le_pow_left₀ hm0.le (show M ≤ 2*L by linarith) 3]
  have h₁ : M^2 * secondMoment f ≤ 44 :=
    (near_second_moment hu hu1 hf (show 4 ≤ M by linarith) hd' hs).2
  have hm : L^2 ≤ (2*M)^2 := by nlinarith
  have hnn : 0 ≤ secondMoment f := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hm hnn]

end
end MaynardTaoAnalytic.Rates
