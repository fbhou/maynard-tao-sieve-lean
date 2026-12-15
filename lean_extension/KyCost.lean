module

public import KyWindow

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact sharp limiting quotient for the cutoff windows. -/
variable {B : ℝ}

lemma basic_cont {c : ℝ} : ContinuousOn (fun z : ℝ => (1+z)⁻¹^3) (Icc 0 c) :=
  ((continuousOn_const.add continuousOn_id).inv₀ (s:=Icc 0 c)
    (fun _ hz => (add_pos_of_pos_of_nonneg zero_lt_one hz.1).ne')).pow 3

lemma basic_price (hb : 0 ≤ B) :
    (∫ z in Icc (0:ℝ) B,(1+z)⁻¹^3) = 1/2-1/(2*(1+B)^2) := by
  let f := fun z : ℝ => -1/(2*(1+z)^2)
  have hd (z : ℝ) (hz : z ∈ uIcc 0 B) : HasDerivAt f ((1+z)⁻¹^3) z := by
    rw [uIcc_of_le hb] at hz
    have h := add_pos_of_pos_of_nonneg zero_lt_one hz.1
    convert (hasDerivAt_const z (-1:ℝ)).div
      ((((hasDerivAt_id' z).const_add 1).pow 2).const_mul 2) (by change 2*(1+z)^2 ≠ 0;positivity) using 1
    norm_num
    field_simp
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr basic_cont.integrableOn_Icc)]
  unfold f
  rw [add_zero]
  field_simp
  ring

lemma first_nn (B : ℝ) : 0 ≤ first B :=
  setIntegral_nonneg measurableSet_Icc fun _ hz => mul_nonneg hz.1 (sq_nonneg _)

lemma total_price (hb : 0 < B) : rho B + first B ≤ 1/2 := by
  have hi : Continuous (fun z => phi B z^2) := (phi_cont B).pow 2
  have hj : Continuous (fun z => z*phi B z^2) := continuous_id'.mul hi
  rw [rho,first,←integral_add hi.continuousOn.integrableOn_Icc hj.continuousOn.integrableOn_Icc]
  have hu := (basic_price (by positivity : 0 ≤ 2*B)).trans_le
    (sub_le_self _ (by positivity))
  refine le_trans ?_ hu
  refine setIntegral_mono_on (hi.continuousOn.integrableOn_Icc.integrable.add
    hj.continuousOn.integrableOn_Icc) basic_cont.integrableOn_Icc measurableSet_Icc ?_
  intro z hz
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hz.1
  have hw := pow_le_pow_left₀ (phi_nn B z) (phi_le B hz.1) 2
  have he : (1+z)*((1+z)⁻¹^2)^2 = (1+z)⁻¹^3 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hw hp.le,he]

lemma overlap_cont (B : ℝ) :
    ContinuousOn (fun z : ℝ => phi B z/(1+z)) (Icc 0 (2*B)) :=
  (phi_cont B).continuousOn.div (by fun_prop)
    (fun _ hz => (add_pos_of_pos_of_nonneg zero_lt_one hz.1).ne')

lemma overlap_lower (hb : 0 < B) : 1/2-2/(1+B) ≤ overlap B := by
  have hi := (basic_cont (c:=2*B)).integrableOn_Icc (μ:=volume)
  have hj := integrableOn_const (C:=(1+B)⁻¹^2) (μ:=volume)
    (isCompact_Icc (a:=0) (b:=2*B)).measure_lt_top.ne
  have h := setIntegral_mono_on (hi.integrable.sub hj)
      (overlap_cont B).integrableOn_Icc measurableSet_Icc (by
    intro z hz
    have ht : 1 ≤ 1+z := le_add_of_nonneg_right hz.1
    have hw : (1+z)⁻¹^2-(1+B)⁻¹^2 ≤ phi B z := by
      rw [phi,max_eq_left hz.1]
      exact le_max_right _ _
    rw [Pi.sub_apply,le_div_iff₀ (zero_lt_one.trans_le ht)]
    have he : (1+z)⁻¹^3*(1+z) = (1+z)⁻¹^2 := by
      have hv := zero_lt_one.trans_le ht
      field_simp
    linarith only [hw,he,mul_le_mul_of_nonneg_left ht (sq_nonneg ((1+B)⁻¹))])
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi hj,basic_price (by positivity),setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by positivity)] at h
  refine le_trans ?_ h
  field_simp
  nlinarith [sq_nonneg B]

lemma rho_pos (hb : 0 < B) : 0 < rho B := by
  have hc := ((phi_cont B).pow 2).continuousOn.integrableOn_Icc (a:=0) (b:=2*B) (μ:=volume)
  rw [rho,integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hc]
  refine lt_of_lt_of_le ?_ (measure_mono (s:=Ioo (0:ℝ) B) ?_)
  · rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))]
    simp [Real.volume_Ioo,hb]
  intro z hz
  change phi B z^2 ≠ 0
  have hv : 0 < (1+B)⁻¹ := by positivity
  have he := (inv_lt_inv₀ (by positivity : 0 < 1+B)
    (add_pos zero_lt_one hz.1)).mpr (add_lt_add_right hz.2 _)
  exact pow_ne_zero _ (ne_of_gt (by
    rw [phi,max_eq_left hz.1.le]
    exact lt_max_of_lt_right (sub_pos.mpr (pow_lt_pow_left₀ he hv.le (by decide)))))

end
end XorOpenProblems.Ky
