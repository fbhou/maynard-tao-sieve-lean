module

public import LadderDressed

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact normalization, first moment and a lower bound for the
windowed amplitude of the inserted single-coordinate factor. -/
variable {a b η : ℝ}

def coef (a b : ℝ) := √(b*(1+b/a))
def leaf (a b t : ℝ) := coef a b / (b+small a t)

lemma coef_sq (ha : 0 < a) (hb : 0 < b) : coef a b^2 = b*(1+b/a) :=
  sq_sqrt (by positivity)

lemma leaf_pos (a : ℝ) (hb : 0 < b) (t : ℝ) : 0 ≤ leaf a b t :=
  div_nonneg (sqrt_nonneg _) (add_nonneg hb.le (small_pos _ _))

lemma leaf_bfn (a : ℝ) (hb : 0 < b) : BFn (leaf a b) := by
  have hc : 0 ≤ coef a b := sqrt_nonneg _
  refine ⟨measurable_const.div (measurable_const.add (small_meas a)),
    coef a b/b,by positivity,fun t => ?_⟩
  rw [abs_of_nonneg (leaf_pos a hb t)]
  exact div_le_div_of_nonneg_left hc hb (le_add_of_nonneg_right (small_pos _ _))

lemma norm_leaf_int (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ico 0 a,leaf a b t^2) = 1 := by
  let K := b*(1+b/a)
  have he : (∫ t in Ico 0 a,leaf a b t^2) = ∫ t in Ico 0 a,K/(b+t)^2 := by
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    rw [leaf,small,ite_eq_left ht,div_pow,coef_sq ha hb]
  have hd (t : ℝ) (ht : t ∈ uIcc 0 a) :
      HasDerivAt (fun x => -K/(b+x)) (K/(b+t)^2) t := by
    rw [uIcc_of_le ha.le] at ht
    simpa using! (hasDerivAt_const t (-K)).div ((hasDerivAt_id' t).const_add b)
      (add_pos_of_pos_of_nonneg hb ht.1).ne'
  have hc : ContinuousOn (fun t => K/(b+t)^2) (Icc 0 a) :=
    continuousOn_const.div (by fun_prop) (fun _ ht =>
      pow_ne_zero _ (add_pos_of_pos_of_nonneg hb ht.1).ne')
  rw [he,←integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr hc.integrableOn_Icc)]
  unfold K
  field_simp
  ring

lemma leaf_seed (ha : 0 < a) (hb : 0 < b) : Seed a (leaf a b) :=
  ⟨leaf_bfn _ hb,fun t _ => leaf_pos _ hb t,norm_leaf_int ha hb⟩

lemma leaf_mean (ha : 0 < a) (hb : 0 < b) :
    mean a (leaf a b) = b*((1+b/a)*price a b-1) := by
  have he : (∫ t in Ico 0 a,(b+t)*leaf a b t^2) = b*(1+b/a)*price a b := by
    rw [← price_int ha.le hb,integral_Icc_eq_integral_Ico,←integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    have hp := add_pos_of_pos_of_nonneg hb ht.1
    rw [leaf,small,ite_eq_left ht,div_pow,coef_sq ha hb]
    field_simp
  have hf := (leaf_bfn a hb).sq
  have hi := hf.on (by simp : volume (Ico 0 a) ≠ ⊤)
  have hv : IntegrableOn (fun t => t*leaf a b t^2) (Ico 0 a) := by
    refine (((small_bdd ha.le).mul hf).on (by simp : volume (Ico 0 a) ≠ ⊤)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [small,ite_eq_left ht]
  simp_rw [add_mul b] at he
  rw [integral_add (hi.integrable.const_mul b) hv,integral_const_mul,norm_leaf_int ha hb] at he
  unfold mean
  linarith only [he]

lemma leaf_gain (ha : 0 < a) (hb : 0 < b) (he : 0 < η) :
    coef a b * (price a b-a/η) ≤ gain a η (leaf a b) := by
  have hi : IntegrableOn (fun t => (b+t)⁻¹) (Ico 0 a) := by
    have hc : ContinuousOn (fun t => (b+t)⁻¹) (Icc 0 a) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun _ ht =>
        (add_pos_of_pos_of_nonneg hb ht.1).ne'
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hj : IntegrableOn (fun _ => 1/η) (Ico 0 a) volume := integrableOn_const (by simp)
  have hr : IntegrableOn (fun t => (1-t/η)*leaf a b t) (Ico 0 a) :=
    (integrable_indicator_iff measurableSet_Ico).mp (gain_int (leaf_seed ha hb) η)
  have h := setIntegral_mono_on ((hi.integrable.sub hj).const_mul (coef a b))
    hr measurableSet_Ico (by
      intro t ht
      have hp := add_pos_of_pos_of_nonneg hb ht.1
      have hc : 0 ≤ coef a b := sqrt_nonneg _
      rw [Pi.sub_apply,leaf,small,ite_eq_left ht]
      field_simp
      linarith only [mul_nonneg hc hb.le])
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub hi hj,←integral_Icc_eq_integral_Ico,price_int ha.le hb,
    setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal ha.le,←mul_div_assoc,mul_one] at h
  exact h

end
end XorOpenProblems.Ladder
