module

public import MaynardTaoAnalytic.WeakPrediction

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Necessity of the lower weight bound. For every sufficiently large
fixed prefix, the root can be fixed while the predicted and the actual
weak shares approach opposite endpoints. -/
open Topology

theorem lower_cutoff_obstruction :
    ∀ᶠ n : ℕ in atTop,∃ (T : ℝ) (b : ℕ → ℝ), log n+sieveConstant < T ∧ T < Mk_val n ∧
      Tendsto b atTop (𝓝 0) ∧
      (∀ᶠ h in atTop,0 < b h ∧ b h ≤ 1 ∧ Rates.root (weights n h (b h)) T) ∧
      Tendsto (fun h => predicted n h (b h) T) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0 < ε → ∀ᶠ h in atTop,∀ F : L2Simplex (n+h+1),
        ‖F‖ = 1 → ⟪F,A_u (weights n h (b h)) F⟫ = twoClassM (b h) n (h+1) →
        0 ≤ actual (n:=n) (h:=h) (b h) F ∧ actual (n:=n) (h:=h) (b h) F < ε := by
  filter_upwards [eventually_gt_atTop 0,log_grows.eventually
    (eventually_gt_atTop (-sieveConstant))] with n hn hL
  change -sieveConstant < log n at hL
  obtain ⟨T,hT,hM⟩ := exists_between (strictly_above_limit hn)
  have ht : 0 < T := by linarith
  have hm := ht.trans hM
  obtain ⟨k,hk,hk'⟩ := exists_between ((one_lt_div ht).mpr hM)
  let q := exp (-sieveConstant)-(n:ℝ)*exp (-T)
  have hq : 0 < q := by
    have h₁ := exp_lt_exp.mpr (show log n + -T < -sieveConstant by linarith)
    rw [exp_add,exp_log (by positivity : 0 < (n:ℝ))] at h₁
    exact sub_pos.mpr h₁
  let b := fun h => weakWeight T q (h+1)
  have hb : Tendsto b atTop (𝓝 0) := (weak_scale ht hq).1.comp (tendsto_add_atTop_nat 1)
  have hs := (tendsto_add_atTop_nat 1).eventually (weak_scale ht hq).2
  refine ⟨T,b,hT,hM,hb,?_,?_,?_⟩
  · filter_upwards [hs,hb.eventually (Iio_mem_nhds zero_lt_one)] with h h₁ h₂
    exact ⟨h₁.1,le_of_lt h₂,weak_root (q:=q) (by unfold q;ring) h₁.2⟩
  · have hden := (hb.const_mul (n*exp (-T))).add_const q
    rw [mul_zero,zero_add] at hden
    have h := (tendsto_const_nhds (x:=q)).div hden hq.ne'
    rw [div_self hq.ne'] at h
    exact h.congr' (hs.mono (fun i hi => (predicted_eq (n:=n) (h:=i) hi.1 hi.2).symm))
  intro ε hε
  have hc := (weak_norm_limit n ht hq (zero_lt_one.trans hk)
    ((lt_div_iff₀ ht).mp hk').le).comp (tendsto_add_atTop_nat 1)
  have hu := hc.div_const ((k-1)*Mk_val n)
  rw [zero_div] at hu
  filter_upwards [hs,hu.eventually (Iio_mem_nhds hε)] with h h₁ h₂ F hF he
  exact ⟨actual_nonneg (n:=n) (h:=h) h₁.1 F,(actual_bound (n:=n) (h:=h) hk F hF he h₁.1 hm).trans_lt h₂⟩

end
end MaynardTaoAnalytic.Relative

