module

public import MaynardTaoAnalytic.QuantileBand
public import MaynardTaoAnalytic.OmittedForm

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Localized testing with an inverse affine weight. No pointwise
resolvent or choice of measurable section is used. -/
open Moments
variable {n : ℕ} {b T m a α : ℝ} {g : ℝ → ℝ}

lemma Band.probe (hg : Band g) (hb : 0 < b) (i : Fin n) :
    Test (fun x => sample b i g x * taper b i x) :=
  (hg.sample_test b i).mul (taper_test hb i)

lemma residual_ineq (ht : T = Mk_val (n+1)) (hα : 0 < α)
    (i : Fin (n+1)) (f z : L2Simplex (n+1)) (hz : defect T z ≤ omitForm T i z f) :
    (2-α)*omitForm T i z f ≤ 2*⟪z,A_op i f⟫ + defect T f/α := by
  have h := defect_nonneg ht (f-α • z)
  have ham : ⟪f,A_u (units (n+1)) z⟫ = ⟪z,A_u (units (n+1)) f⟫ := by
    rw [real_inner_comm];exact A_u_isSymmetric _ _ _
  rw [defect,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hα.le,mul_pow,
    real_inner_smul_right,real_inner_comm z f,map_sub,map_smul,inner_sub_left,inner_sub_right,
    inner_smul_right,real_inner_smul_left,inner_sub_right,inner_smul_right,ham] at h
  rw [← sub_le_iff_le_add',le_div_iff₀ hα]
  unfold defect omitForm at *
  linarith only [h,mul_le_mul_of_nonneg_left hz (sq_nonneg α)]

lemma Band.pair_cap (hg : Band g) (hb : 0 < b) (i : Fin (n+1)) (f H : L2Simplex (n+1)) (a : ℝ) :
    2*a*⟪(hg.probe hb i).act f,H⟫ ≤
      a^2*E f (sample b i g) + E H (fun x => sample b i g x * taper b i x ^ 2) := by
  have h₁ := hg.sample_test b i
  have h₂ := h₁.mul ((taper_test hb i).pow 2)
  have h₃ := hg.probe hb i
  rw [← h₃.pair,mix,E,E,← integral_const_mul,← integral_const_mul,
    ← integral_add ((h₁.ev_int f).const_mul _) (h₂.ev_int H)]
  refine integral_mono ((h₃.mix_int f H).const_mul _)
    (((h₁.ev_int f).const_mul _).add (h₂.ev_int H)) fun x => ?_
  exact sub_nonneg.mp (by
    convert mul_nonneg (hg.range (quantile b (x i))).1
      (sq_nonneg (a*f x - taper b i x*H x)) using 1
    unfold sample;ring)

lemma Band.probe_lower (hg : Band g) (hb : 0 < b) (i : Fin (n+1))
    (hm : m = Mk_val n) (ht : a ≤ T-m) (ht' : a*b ≤ m)
    (f : L2Simplex (n+1)) :
    a*E f (sample b i g) ≤ omitForm T i ((hg.probe hb i).act f) f := by
  let h := hg.probe hb i
  let X := h.sqrt.act f
  rw [omitted_test _ h (fun _ hj => sample_fixed hj b g)]
  refine le_trans ?_ (omit_slice hm T i X)
  rw [← real_inner_self_eq_norm_sq,← axis_form,← real_inner_smul_left,
    ← real_inner_smul_left,← inner_add_left,L2.inner_def,E,← integral_const_mul]
  refine integral_mono_ae (((hg.sample_test b i).ev_int f).const_mul _)
    (L2.integrable_inner _ _) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _),h.sqrt.ae f,
    Lp.coeFn_add ((T-m) • X) (m • axis i X),Lp.coeFn_smul (T-m) X,
    Lp.coeFn_smul m (axis i X),axis_ae i X] with x hx hx' h₁ h₂ h₃ h₄
  have hp : 0 < 1+b*x i := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb.le (hx.1 _))
  have he : a ≤ (T-m+m*x i)*taper b i x := by
    rw [taper,← div_eq_mul_inv,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right ht' (hx.1 i)]
  have hy : X x = √(sample b i g x*taper b i x)*f x := hx'
  have hs := Real.sq_sqrt ((hg.probe hb i).range x hx).1
  simp only [Real.inner_apply,h₁,h₂,h₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h₄,hy]
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg ((hg.sample_test b i).range x hx).1
    (sq_nonneg (f x)))).trans_eq ?_
  linear_combination -((T-m+m*x i)*(f x)^2) * hs

end
end MaynardTaoAnalytic.Gap

