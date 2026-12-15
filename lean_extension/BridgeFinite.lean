module

public import BridgeScore
public import MaynardTaoAnalytic.HighDimensionalGap

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A lower bound on the reciprocal threshold from a compressed
eigenfunction, without using second differences of higher levels. -/
open Real

variable {n : ℕ} {q m g : ℝ}

def Stable (n : ℕ) (q : ℝ) : Prop :=
  ∃ hq : 0 < q,lambda2 (snoc_positive (units_pos (n+2)) hq) = Mk_val (n+2)

lemma stable_le (ht : Stable n q) : q ≤ 1 := by
  obtain ⟨hq,h⟩ := ht
  exact under_each (units_pos (n+2)) hq h 0

lemma continuous_second (h : Mk_val (n+1) < second n) :
    ∃ f : CSimplex (n+2), ‖toL2 f‖=1 ∧ ⟪Fhat (units_pos (n+2)),toL2 f⟫=0 ∧
         A_u (units (n+2)) (toL2 f) = second n • toL2 f := by
  obtain ⟨x,hx,ho,he,_⟩ := second_symmetric h
  obtain ⟨y,hy⟩ := Low.continuous_eigen (units_pos (n+2)) ((boundary n).trans_lt h) he
  refine ⟨‖x‖⁻¹ • y,?_⟩
  rw [map_smul,hy,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),real_inner_smul_right,real_inner_comm x,ho,
      mul_zero,map_smul,he,smul_comm]
  exact ⟨rfl,rfl,rfl⟩

theorem finite_test (ht : Stable n q) (hM : m = Mk_val (n+2)) (hG : g = gap n)
    (hc : Mk_val (n+1) < m-g) (k : ℕ)
    (ha : (m/(m-g))^k ≤ 2) (hb : missed n k (m-g) ≤ 1)
    (hδ : 0 ≤ 1-8*(missed n k (m-g))^2) :
    (1-8*(missed n k (m-g))^2)*(log (1+m/g)-harmonicSum (n+2)) ≤ m/q+72 := by
  have hg : 0 < g := hG.symm ▸ (spectralGap_pos (units_pos (n+2))).1
  have hl := (Mk_val_nonneg (n+1)).trans_lt hc
  have hm : 0 < m := by linarith
  have hl' : m-g=second n := by rw [hM,hG,gap_eq];ring
  obtain ⟨f,hf,ho,he⟩ := continuous_second (hc.trans_eq hl')
  rw [←hl'] at he
  obtain ⟨hq,hs⟩ := ht
  have h := integrated_score hf hm hM hg hl he k ha hb hδ
  have hv := dual_bound (units_pos (n+2)) hq hs hf ho (profile_fit hg hm f)
  change _ - (Mk_val (n+2)*_ - _) ≤ 1/q at hv
  rw [←hM] at hv
  have hr := h.trans hv
  apply le_of_mul_le_mul_right _ (inv_pos.mpr hm)
  simp only [div_eq_mul_inv] at hr ⊢
  have hw : m*q⁻¹*m⁻¹ = q⁻¹ := by field_simp
  linarith only [hr,hw]

lemma power_ratios {N b : ℝ} {k : ℕ} (hN : 4 ≤ N) (hm : 0 < m)
    (hL : 1 ≤ log N) (hsize : 8*m*log N ≤ N) (hk : (k:ℝ)=N^2)
    (hb : 0 ≤ b) (hi : 1/2 ≤ N*(m-b))
    (hg : 0 < g) (hs : 2*N^2*g ≤ m) :
    b < m-g ∧ (m/(m-g))^k ≤ 2 ∧ N*(b/(m-g))^k ≤ 1/N := by
  have hN0 : 0 < N := by linarith
  have hT : 2*m ≤ N := by nlinarith
  have hgap : 4*N*g ≤ 1 := by
    apply le_of_mul_le_mul_left _ hN0
    linarith
  have hdiff : 1 ≤ 4*N*((m-g)-b) := by linarith only [hgap,hi]
  have hlt : b < m-g := by nlinarith
  have hl := hb.trans_lt hlt
  refine ⟨hlt,?_,?_⟩
  · have hx := one_add_mul_le_pow (show -2 ≤ -(g/m) by
      rw [neg_le_neg_iff,div_le_iff₀ hm];linarith) k
    have hy : 1 + -(g/m) = (m-g)/m := by field_simp;ring
    rw [hy,hk] at hx
    have hv : N^2*(g/m) ≤ 1/2 := by
      rw [←mul_div_assoc,div_le_iff₀ hm]
      linarith
    rw [show m/(m-g) = ((m-g)/m)⁻¹ by rw [inv_div],inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [hv,hx]
  have he : b/(m-g) ≤ exp (-(1/(4*N*m))) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ hl]
    have hv : 1/(4*N*m)*(m-g) ≤ 1/(4*N) := by
      calc
        _ ≤ 1/(4*N*m)*m := mul_le_mul_of_nonneg_left (sub_le_self _ hg.le) (by positivity)
        _ = _ := by field_simp
    have hx : 1/(4*N) ≤ (m-g)-b := by rw [div_le_iff₀ (by positivity)];linarith only [hdiff]
    linarith only [hv,hx]
  have hh := pow_le_pow_left₀ (div_nonneg hb hl.le) he k
  rw [← exp_nat_mul,hk] at hh
  have hz : N^2 * -(1/(4*N*m)) ≤ -(2*log N) := by
    rw [mul_neg,neg_le_neg_iff,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsize hN0.le]
  refine (mul_le_mul_of_nonneg_left (hh.trans (exp_le_exp.mpr hz)) hN0.le).trans_eq ?_
  rw [exp_neg,two_mul,exp_add,exp_log hN0]
  field_simp

end
end XorOpenProblems.Bridge
