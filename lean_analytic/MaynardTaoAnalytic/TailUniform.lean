module

public import MaynardTaoAnalytic.TailStability

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The one-step lower bound extends to cores with zero entries.
Only the nonzero unit entries are kept fixed during regularization. -/
open Finset Set Topology
variable {n : ℕ} {m T b ε : ℝ}

lemma q_change (hm : 0 < m) (ht : m ≤ T) (hb : b ≤ 1) :
    qThresh m b - qThresh T b ≤ (T-m)/m := by
  by_cases hp : 0 < b
  · let x := b⁻¹-1
    have hx : 0 ≤ x := sub_nonneg.mpr ((one_le_inv₀ hp).mpr hb)
    have h : m*x*exp (-m*x) ≤ 1 := by
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (m*x)]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(T-m)*x)) (Real.exp_pos (-m*x)).le
    rw [← Real.exp_add, show -m*x+ -(T-m)*x = -T*x by ring] at h₁
    rw [qThresh,ite_eq_left hp,qThresh,ite_eq_left hp,le_div_iff₀ hm]
    change (exp (-m*x) - exp (-T*x))*m ≤ T-m
    linarith only [mul_le_mul_of_nonneg_right h₁ hm.le,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht)]
  · simp only [qThresh,ite_eq_right hp,sub_self]
    exact div_nonneg (sub_nonneg.mpr ht) hm.le

lemma q_cont (b : ℝ) : Continuous (fun t => qThresh t b) := by
  unfold qThresh;split_ifs <;> fun_prop

theorem stability {a : Fin n → ℝ} (ha : ∀ i,0 ≤ a i)
    (hm : m = M_var_any a) (hm0 : 0 < m) (ht : T = M_var_any (Fin.snoc a 1))
    (S : Finset (Fin n)) (hS : ∀ i ∈ S,a i = 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (T-m)*(qThresh m b - loss ε m (T-m) S.card) ≤ M_var_any (Fin.snoc a b) - m := by
  cases n with
  | zero => exact (hm0.ne hm.symm).elim
  | succ n =>
    let v := fun r : ℝ => fun i => if i ∈ S then 1 else a i+r
    have hv : Tendsto v (𝓝[>] 0) (𝓝 a) := by
      have hv0 : v 0 = a := by
        ext i
        by_cases h : i ∈ S
        · simp [v,h,hS i h]
        · simp [v,h]
      have hc : Continuous v := continuous_pi fun i => by unfold v;split_ifs <;> fun_prop
      simpa only [hv0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have hs (x : ℝ) : Tendsto (fun r => M_var (Fin.snoc (v r) x))
        (𝓝[>] 0) (𝓝 (M_var (Fin.snoc a x))) := by
      have h : Tendsto (fun r => Fin.snoc (α:=fun _ => ℝ) (v r) x)
          (𝓝[>] 0) (𝓝 (Fin.snoc a x)) := by
        rw [tendsto_pi_nhds]
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last];exact tendsto_const_nhds
        · intro j;simp only [Fin.snoc_castSucc];exact tendsto_pi_nhds.mp hv j
      exact ((continuous_M_var (n+1)).tendsto _).comp h
    have hv' : Tendsto (fun r => M_var (v r)) (𝓝[>] 0) (𝓝 m) := by
      rw [hm];exact ((continuous_M_var n).tendsto _).comp hv
    have hd : Tendsto (fun r => M_var (Fin.snoc (v r) 1)-M_var (v r))
        (𝓝[>] 0) (𝓝 (T-m)) := by rw [ht];exact (hs 1).sub hv'
    have he := (tendsto_const_nhds (x:=ε)).add (hd.div hv' hm0.ne')
    have hg := he.add (((tendsto_const_nhds (x:=(1/ε)^2))).mul
      ((tendsto_const_nhds (x:= (1:ℝ))).sub (hd.const_mul (S.card:ℝ))))
    have hq := ((q_cont b).tendsto _).comp hv'
    refine le_of_tendsto_of_tendsto (hd.mul (hq.sub hg)) ((hs b).sub hv') ?_
    filter_upwards [self_mem_nhdsWithin,hv'.eventually (Ioi_mem_nhds hm0)] with r hr hm'
    change 0 < r at hr
    have hp : ∀ i,0 < v r i := by
      intro i;unfold v;split_ifs
      · exact zero_lt_one
      · exact add_pos_of_nonneg_of_pos (ha i) hr
    exact stability_pos hp rfl hm' rfl S (fun i hi => by simp [v,hi]) hb hb1 hε hε1

end
end MaynardTaoAnalytic.Append

