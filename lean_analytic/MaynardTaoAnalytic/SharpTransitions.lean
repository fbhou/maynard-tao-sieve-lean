module

public import MaynardTaoAnalytic.PowerFamily

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! First-order equivalents at both off-critical powers, with the
integer floor and the five half weights as stated in Paper IV. -/
open Topology
variable {b α : ℝ}

def count (α : ℝ) (n : ℕ) := ⌊(n:ℝ)^α⌋₊

lemma count_ratio (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => (count α n:ℝ)/(n:ℝ)^α) atTop (𝓝 1) := by
  rcases hα.eq_or_lt with h|h
  · subst α;simp [count]
  exact tendsto_nat_floor_div_atTop.comp
    ((tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem subcritical_power (hb : 0 < b) (hα : 0 ≤ α) (h : α < 1/b) :
    Tendsto (fun n : ℕ => (twoClassM b n ⌊(n:ℝ)^α⌋₊-Mk_val n)*(n:ℝ)^(1/b-α))
      atTop (𝓝 (exp (-sieveConstant*(1/b-1)))) := by
  have hh : Tendsto (fun n : ℕ => log (id n)-1*log n) atTop (𝓝 0) := by simp
  have hz := power_family (r:=id) (h:=count α) hb h tendsto_id hh zero_lt_one (count_ratio hα)
  rw [one_mul,show sieveConstant*(1-1/b) = -sieveConstant*(1/b-1) by ring] at hz
  exact hz

theorem supercritical_power (hb : 0 < b) (h : 1/b < α) :
    Tendsto (fun n : ℕ => (twoClassM b n ⌊(n:ℝ)^α⌋₊-b*Mk_val ⌊(n:ℝ)^α⌋₊)*
      (n:ℝ)^(α*b-1)) atTop (𝓝 (b*exp (-sieveConstant*(b-1)))) := by
  have ha := (one_div_pos.mpr hb).trans h
  have h₁ : Tendsto (count α) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h₂ := power_log zero_lt_one (count_ratio ha.le)
  rw [log_one] at h₂
  have h₃ : Tendsto (fun n : ℕ => (id n:ℝ)/(n:ℝ)^(1:ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [id_eq,Real.rpow_one,div_self (by positivity : (n:ℝ) ≠ 0)]
  have h₄ : 1 < α / b⁻¹ := by rw [div_inv_eq_mul];exact (div_lt_iff₀ hb).mp h
  have hz := (power_family (r:=count α) (h:=id) (inv_pos.mpr hb) h₄ h₁ h₂ zero_lt_one h₃).const_mul b
  rw [one_mul,div_inv_eq_mul,show sieveConstant*(1-1/b⁻¹) = -sieveConstant*(b-1) by
    rw [div_inv_eq_mul];ring] at hz
  refine hz.congr (fun n => ?_)
  simp only [id_eq,count,twoClassM_swap hb]
  ring

theorem five_half_leading :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(M_var_any (halfJoin n 5)-Mk_val n))
      atTop (𝓝 (5*exp (-sieveConstant))) := by
  have h₁ : Tendsto (fun n : ℕ => log (id n)-1*log n) atTop (𝓝 0) := by simp
  have h₂ : Tendsto (fun n : ℕ => (↑(5:ℕ):ℝ)/(n:ℝ)^(0:ℝ)) atTop (𝓝 5) := by simp
  have hz := power_family (r:=id) (h:=fun _ => 5) (b:=1/2) (by norm_num) (by norm_num : (0:ℝ) < 1/(1/2))
    tendsto_id h₁ (by norm_num) h₂
  norm_num at hz
  refine hz.congr (fun n => ?_)
  change (M_var_any (halfJoin n 5)-Mk_val n)*(n:ℝ)^_ = _
  rw [mul_comm]

end
end MaynardTaoAnalytic.Relative

