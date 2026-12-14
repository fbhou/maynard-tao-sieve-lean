module

public import MaynardTaoAnalytic.ProductDensity

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Variance under independent uniform quantiles on intervals of
different lengths. The ambient integral is over physical coordinates. -/
open Set
variable {n : ℕ} {b d q : ℝ} {v : Vec n}

def chance (d q : ℝ) := min q d/d
def fluct (b d q t : ℝ) := hit b q t - chance d q
def center (v : Vec n) (q : ℝ) := (∑ i,chance (v i) q)/(n:ℝ)

lemma chance_range (hd : 0 < d) (hq : 0 ≤ q) : 0 ≤ chance d q ∧ chance d q ≤ 1 :=
  ⟨div_nonneg (le_min hq hd.le) hd.le,(div_le_one hd).mpr (min_le_right _ _)⟩

lemma fluct_bound (hd : 0 < d) (hq : 0 ≤ q) (b t : ℝ) : |fluct b d q t| ≤ 1 := by
  rw [fluct,abs_le]
  obtain ⟨hl,hu⟩ := hit_range b q t
  obtain ⟨h₁,h₂⟩ := chance_range hd hq
  constructor <;> linarith

lemma fluct_meas (b d q : ℝ) : Measurable (fluct b d q) := by
  have h : Measurable (quantile b) := by unfold quantile;fun_prop
  exact (Measurable.ite (measurableSet_le h measurable_const)
    measurable_const measurable_const).sub_const _

lemma hit_meas (b q : ℝ) : Measurable (hit b q) := by
  have h : Measurable (quantile b) := by unfold quantile;fun_prop
  exact Measurable.ite (measurableSet_le h measurable_const) measurable_const measurable_const

lemma fluct_zero (hb : 0 < b) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) :
    (∫ t,coord b d t * fluct b d q t) = 0 := by
  have hi : Integrable (fun t => coord b d t * hit b q t) := by
    have hc := coord_int hb d
    refine hc.mono' (hc.aestronglyMeasurable.mul (hit_meas b q).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (coord_nonneg hd _ _) (hit_range _ _ _).1)]
    exact mul_le_of_le_one_right (coord_nonneg hd _ _) (hit_range _ _ _).2
  simp only [fluct,mul_sub]
  rw [integral_sub hi ((coord_int hb d).mul_const _),coord_hit hb hd hd1 hq,integral_mul_const,
    coord_one hb hd hd1,one_mul,chance,sub_self]

lemma Cut.second_int (hv : Cut v) (hb : 0 < b) (hq : 0 ≤ q) (i j : Fin n) :
    Integrable (fun x => law b v x * (fluct b (v i) q (x i)*fluct b (v j) q (x j))) := by
  refine (hv.int hb).mono' ((hv.int hb).aestronglyMeasurable.mul (Measurable.aestronglyMeasurable
    (((fluct_meas _ _ _).comp (measurable_pi_apply i)).mul
      ((fluct_meas _ _ _).comp (measurable_pi_apply j))))) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hv.nonneg b x),abs_mul]
  exact mul_le_of_le_one_right (hv.nonneg b x)
    ((mul_le_of_le_one_right (abs_nonneg _) (fluct_bound (hv.pos j) hq _ _)).trans
      (fluct_bound (hv.pos i) hq _ _))

lemma Cut.second {v : Vec (n+1)} (hv : Cut v) (hb : 0 < b) (hq : 0 ≤ q)
    (i j : Fin (n+1)) :
    (∫ x,law b v x * (fluct b (v i) q (x i)*fluct b (v j) q (x j))) ≤
      if j = i then 1 else 0 := by
  have hi := hv.second_int hb hq i j
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,← hv.prob hb]
    refine integral_mono hi (hv.int hb) fun x => ?_
    apply mul_le_of_le_one_right (hv.nonneg _ _)
    rw [← sq,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (fluct_bound (hv.pos i) hq _ _)
  rw [ite_eq_right h,slice_integral i hi,integral_integral_swap (slice_integrable i hi)]
  apply le_of_eq
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have he (t : ℝ) : law b v (i.insertNth t x) =
      coord b (v i) t * ∏ l, coord b (v (i.succAbove l)) (x l) := by
    rw [law,Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  obtain ⟨l,hl⟩ : ∃ l,i.succAbove l = j := by
    revert h
    refine i.succAboveCases ?_ ?_ j
    · exact fun h => (h rfl).elim
    exact fun l _ => ⟨l,rfl⟩
  subst j
  simp only [he,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  simp_rw [mul_mul_mul_comm (coord b (v i) _) _ (fluct b (v i) _ _) _]
  rw [integral_mul_const,fluct_zero hb (hv.pos i) (hv.bound i) hq,zero_mul]
  rfl

end
end MaynardTaoAnalytic.Gap

