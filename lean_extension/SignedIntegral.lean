module

public import SignedBudget
public import MaynardTaoAnalytic.RowCopy

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating the geometric estimate. No measurability of a choice
of majorants is required. -/
variable {n : ℕ} {f : CSimplex (n+2)} {lam r : ℝ}

lemma changes_nonneg (f : CSimplex (n+2)) (r t : ℝ) : 0 ≤ changes f r t :=
  integral_nonneg fun _ => abs_nonneg _

lemma change_bdd (f : CSimplex (n+2)) (r : ℝ) : BFn (changes f r) := by
  let h := (ext_fit f).toBFn
  have hx : BFn (fun p : ℝ × Vec (n+1) => layer f (r*p.1) p.2) :=
    h.rows (t:=fun p => r*p.1) (by fun_prop) measurable_snd
  have hy : BFn (fun p : ℝ × Vec (n+1) => layer f p.1 p.2) :=
    h.rows measurable_fst measurable_snd
  have he : changes f r = fun t => ∫ y,|J (layer f (r*t) y)-J (layer f t y)| ∂μSimplex (n+1) := by
    ext t
    apply zero_extend_int (simplex_measurableSet _)
    intro y hy
    simp [not_ne_iff.mp (mt ((layer_unit f _).supp y) hy),J]
  rw [he]
  exact (abs_bfn ((hx.mul (abs_bfn hx)).sub (hy.mul (abs_bfn hy)))).integrate _

lemma sum_shells {F : ℝ → ℝ} (h : BFn F) (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℕ) :
    (∫ x in Icc (r^k) 1,F x) =
      ∑ i ∈ Finset.range k, ∫ x in Icc r 1,r^i*F (r^i*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : r^(k+1) ≤ r^k := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr'
    have he := intervalIntegral.smul_integral_comp_mul_left F (r^k) (a:=r) (b:=1)
    rw [mul_one,←pow_succ,smul_eq_mul,intervalIntegral.integral_of_le hr',
        intervalIntegral.integral_of_le hv,←integral_Icc_eq_integral_Ioc,
        ←integral_Icc_eq_integral_Ioc] at he
    rw [h.join hv (pow_le_one₀ hr hr'),ih,Finset.sum_range_succ,integral_const_mul,he,add_comm]

lemma sum_change (hf : Above lam f) (hr : 0 < r) (hr' : r ≤ 1) (k : ℕ) :
    Mk_val (n+1)*r^2*(∫ t in Icc (r^k) 1,changes f r t) ≤ 16*lam*(1-r) := by
  have hb := change_bdd f r
  have hi (i : ℕ) : IntegrableOn (fun x => r^i*changes f r (r^i*x)) (Icc r 1) :=
    (hb.interval (v:=fun x => r^i*x) (by fun_prop)).integrable.const_mul _
  have hv := integrable_finsetSum (Finset.range k) fun i _ => (hi i).integrable
  have he : 16*lam*(1-r) = ∫ _x in Icc r 1,16*lam := by
    rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hr'),
      smul_eq_mul,mul_comm]
  rw [he,sum_shells hb hr.le hr',←integral_finsetSum _ (fun i _ => hi i),←integral_const_mul,
    integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  refine setIntegral_mono_on (IntegrableOn.mono_set (s:=Ioo r 1) (t:=Icc r 1) (hv.const_mul _) Ioo_subset_Icc_self)
    (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo ?_
  intro x hx
  have hm := Mk_val_nonneg (n+1)
  refine le_trans ?_ (geometric hf hr hr' (hr.trans hx.1).le hx.2 k)
  rw [sq,←mul_assoc,mul_assoc (Mk_val _*r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_assoc,mul_comm r (r^i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1.le (by positivity))
    (changes_nonneg _ _ _)

lemma changes_limit (f : CSimplex (n+2)) (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun k : ℕ => ∫ x in Icc (r^k) 1,changes f r x) atTop
      (𝓝 (∫ x in Icc (0:ℝ) 1,changes f r x)) := by
  have hb := change_bdd f r
  obtain ⟨C,hC,h⟩ := hb.bounded
  have hz : Tendsto (fun k : ℕ => ∫ x in Icc (0:ℝ) (r^k),changes f r x) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C
    rw [mul_zero] at hh
    apply squeeze_zero_norm _ hh
    intro k
    have he := norm_setIntegral_le_of_norm_le_const
      (μ:=volume) (s:=Icc (0:ℝ) (r^k)) (f:=changes f r) (C:=C)
      isCompact_Icc.measure_lt_top (fun x _ => by rw [Real.norm_eq_abs];exact h x)
    rw [Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by positivity)] at he
    exact he
  have hl := tendsto_const_nhds (x:=(∫ x in Icc (0:ℝ) 1,changes f r x)) |>.sub hz
  rw [sub_zero] at hl
  refine hl.congr fun k => ?_
  rw [hb.join (pow_nonneg hr.le k) (pow_le_one₀ hr.le hr'.le),add_sub_cancel_left]

theorem radial_integral (hf : Above lam f) (hr : 0 < r) (hr' : r < 1) :
    Mk_val (n+1)*r^2*(∫ t in Icc (0:ℝ) 1,changes f r t) ≤ 16*lam*(1-r) :=
  le_of_tendsto ((changes_limit f hr hr').const_mul _) (Eventually.of_forall (sum_change hf hr hr'.le))

end
end XorOpenProblems.Signed
