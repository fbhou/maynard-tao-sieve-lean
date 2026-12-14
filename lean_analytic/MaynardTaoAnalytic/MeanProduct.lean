module

public import MaynardTaoAnalytic.ProductTail

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The mean squared distance to a one-coordinate product goes
to zero for arbitrary trials of vanishing deficit. -/
open Topology Set
variable {n : ℕ} {k : ℝ}

def meanDist (f : L2Simplex (n+2)) :=
  (∑ i,∫ x,distSq f i x)/((n+2:ℕ):ℝ)

lemma long_bound (f : L2Simplex (n+2)) (hf : ‖f‖ = 1) (hk : 0 < k) :
    (∑ i,longMass f (k/scale n) i)/((n+2:ℕ):ℝ) ≤
      2/(1+k) + (1+k)*variance f (k/(1+k)) := by
  let N := ((n+2:ℕ):ℝ)
  let d := k/scale n
  let q := k/(1+k)
  let F := onSimplex (n+2) f
  let S i := {x : Vec (n+2) | d < x i}
  have hn : 0 < N := by unfold N;positivity
  have hm (i : Fin (n+2)) : MeasurableSet (S i) :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold q; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hi := L2Simplex.integrable_sq_onSimplex f
  have hv := variance_int f hq
  have he : (∫ x,F x^2) = 1 := by change I_func _ f = 1;rw [L2Simplex.I_func_eq_norm_sq,hf,one_pow]
  have hI (i) (_ : i ∈ Finset.univ) := hi.indicator (hm i)
  have hL : (∑ i,longMass f d i) = ∫ x, ∑ i, (S i).indicator (fun y => F y^2) x := by
    rw [integral_finsetSum _ hI]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator (hm i)).symm
  change (∑ i,longMass f d i)/N ≤ 2/(1+k) + (1+k)*variance f q
  conv_rhs => lhs; rw [show 2/(1+k) = 2/(1+k)*(∫ x,F x^2) by rw [he,mul_one]]
  rw [hL,variance,← integral_div,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hv.const_mul _)]
  refine integral_mono ((integrable_finsetSum _ hI).div_const _)
    ((hi.const_mul _).add (hv.const_mul _)) fun x => ?_
  change (∑ i,(S i).indicator (fun y => F y^2) x)/N ≤
    2/(1+k)*F x^2+(1+k)*(F x^2*(empirical q x-q)^2)
  have hsum : (∑ i,(S i).indicator (fun y => F y^2) x) = ((high d x).card:ℝ)*F x^2 := by
    simp only [S,indicator,mem_ofPred_eq,high,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul]
  rw [hsum]
  by_cases hz : F x = 0
  · simp [hz]
  have hx := (trial_ext f).supp x hz
  have h₀ : empirical q x - q = 1/(1+k) - ((high d x).card:ℝ)/N := by
    unfold q;rw [count_identity hk hx]
    change (1-ratio N k (high d x).card)/(1+k) = _
    unfold ratio;field_simp
  have hu : ((high d x).card:ℝ)/N ≤ 2/(1+k)+(1+k)*(empirical q x-q)^2 := by
    rw [show ((high d x).card:ℝ)/N = 1/(1+k)-(empirical q x-q) by linarith]
    have ha := sq_nonneg (1+(1+k)*(empirical q x-q))
    have hb := sq_nonneg ((1+k)*(empirical q x-q))
    field_simp
    linarith
  rw [mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (F x))]

lemma meanDist_bound (f : L2Simplex (n+2)) (hf : ‖f‖ = 1) (hk : 0 < k) :
    meanDist f ≤ shortError f k + 6/(1+k) + 2*(1+k)*variance f (k/(1+k)) := by
  let N := ((n+2:ℕ):ℝ)
  let d := k/scale n
  have hn : 0 < N := by unfold N;positivity
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => dist_bound f i hk)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at h
  let A := ∑ i,longMass f d i
  let B := ∑ i,pMass f i
  have hh : meanDist f ≤ shortError f k + 2*(A/N + (1/(1+k))*(B/N)) := by
    refine (div_le_div_of_nonneg_right h hn.le).trans ?_
    unfold shortError A B d N
    exact le_of_eq (by ring)
  have hb : B/N ≤ 1 := (div_le_one hn).mpr (pMass_total hf)
  have hc := mul_le_of_le_one_right (show 0 ≤ 1/(1+k) by positivity) hb
  have ha : A/N ≤ 2/(1+k)+(1+k)*variance f (k/(1+k)) := long_bound f hf hk
  exact hh.trans (by
    rw [show 6/(1+k) = 2*(2/(1+k)+1/(1+k)) by ring]
    linarith)

theorem near_product_limit {F : ∀ n,L2Simplex (n+2)} (hF : Near F) :
    Tendsto (fun n => meanDist (F n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (tendsto_const_nhds (x:=(6:ℝ))).div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (gt_mem_nhds hε))).exists
  have hq : k/(1+k) ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have h := ((hF.short_part hk).add_const (6/(1+k))).add
    ((hF.variance hq).const_mul (2*(1+k)))
  rw [zero_add,mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show 6/(1+k) < ε from hk'))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ meanDist (F n) from
    div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by positivity))]
  exact (meanDist_bound _ (hF.unit n) hk).trans_lt hn

end
end MaynardTaoAnalytic.Empirical
