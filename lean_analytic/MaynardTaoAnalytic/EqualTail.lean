module

public import MaynardTaoAnalytic.RelativeAsymptotics

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The relative equivalent for a single appended class. -/
open Topology Finset
variable {r h : ℕ → ℕ} {b : ℝ}

def classMass (b : ℝ) (n h : ℕ) := (h:ℝ)*exp (-Mk_val n/b)

lemma classMass_eq (b : ℝ) (n h : ℕ) :
    Q n (fun _ : Fin h => b) = classMass b n h := by
  simp [Q,classMass,nsmul_eq_mul]

lemma class_size {n h : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hm : Mk_val n ≤ 2*log n) (hq : classMass b n h ≤ 1) : (h:ℝ) ≤ (n:ℝ)^(2/b) := by
  have hn' : (0:ℝ) < n := by positivity
  rw [Real.rpow_def_of_pos hn']
  unfold classMass at hq
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at hq
  exact hq.trans (exp_le_exp.mpr ((div_le_div_of_nonneg_right hm hb.le).trans_eq (by ring)))

theorem equal_ratio (hb : 0 < b) (hr : Tendsto r atTop atTop)
    (hh : ∀ᶠ n in atTop,0 < h n)
    (hq : Tendsto (fun n => classMass b (r n) (h n)*(log (r n))^4) atTop (𝓝 0)) :
    Tendsto (fun n => (twoClassM b (r n) (h n)-Mk_val (r n))/classMass b (r n) (h n))
      atTop (𝓝 (exp sieveConstant)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(2*exp sieveConstant)
  have hη : 0 < η := by unfold η;positivity
  filter_upwards [hr.eventually (relative_asymptotics b (2/b) η hη),
    hr.eventually base_upper,hr.eventually (eventually_gt_atTop 0),
    (log_grows.comp hr).eventually (eventually_ge_atTop 1),hh,
    hq.eventually (Iio_mem_nhds zero_lt_one)]
    with n hw hM hn hL hh' hq'
  change 1 ≤ log (r n) at hL
  change classMass b (r n) (h n)*(log (r n))^4 < 1 at hq'
  have hp : 0 < classMass b (r n) (h n) := by unfold classMass;positivity
  have hc : classMass b (r n) (h n) ≤ 1 :=
    (le_mul_of_one_le_right hp.le (one_le_pow₀ hL)).trans hq'.le
  have hs := class_size hb hn (by linarith) hc
  have h₁ := hw (fun _ : Fin (h n) => b) (fun _ => hb) (fun _ => le_rfl) hs (by
    change Q (r n) (fun _ : Fin (h n) => b) ≤ _
    rw [classMass_eq,le_div_iff₀ (by positivity)];exact hq'.le)
  change |twoClassM b (r n) (h n)-Mk_val (r n) - exp sieveConstant*Q (r n) (fun _ : Fin (h n) => b)| ≤
    η * (exp sieveConstant*Q (r n) (fun _ : Fin (h n) => b)) at h₁
  rw [classMass_eq] at h₁
  rw [Real.dist_eq,div_sub' hp.ne',mul_comm (classMass b (r n) (h n)) (exp sieveConstant),abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  have he : η * exp sieveConstant = ε/2 := by unfold η;field_simp
  linarith only [h₁,congrArg (· * classMass b (r n) (h n)) he,mul_pos hε hp]

lemma log_pow_decay {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => (log n)^4 / (n:ℝ)^z) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ) hz).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h

end
end MaynardTaoAnalytic.Relative

