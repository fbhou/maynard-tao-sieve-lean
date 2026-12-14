module

public import MaynardTaoAnalytic.FluxChange

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Error propagation with a common polynomial. The ground state
itself is never differentiated. -/
open Set Relative

def tol : ℝ := 1/200000
lemma tol_pos : 0 < tol := by norm_num [tol]
lemma tol_nn : 0 ≤ tol := tol_pos.le

def discrepancy (q : Binary) (t y z : ℝ) := flux (Mk_val 3) q t y z - flux target small t y z
def slackError (q : Binary) (t y z : ℝ) := residual (Mk_val 3) q t y z - residual target small t y z

lemma norm_safe : 1 ≤ Mk_val 3 ∧ Mk_val 3 ≤ 2 := by
  constructor <;> linarith [three_range]
lemma target_safe : 1 ≤ target ∧ target ≤ 2 := by
  constructor <;> linarith [target_range]
lemma norm_error : |Mk_val 3-target| *7 ≤ tol := by
  unfold tol;linarith [norm_three]

variable {q p : Binary} {t y z : ℝ}

lemma small_bound : BoundedBy small 7 := fun h => (small_max h).trans (by norm_num)
lemma Profile.bounded (hq : Profile q) : BoundedBy q 7 := fun h => hq.bound h
lemma Profile.error (hq : Profile q) : BoundedBy (fun y z => q y z-small y z) tol :=
  fun h => hq.close h
lemma Profile.reg_error (hq : Profile q) : R2 (fun y z => q y z-small y z) :=
  fun hy hz => (hq.reg hy hz).sub (small_reg hy hz)

lemma short_sub (hq : R2 q) (hp : R2 p) (t y z : ℝ) :
    short (fun a b => q a b-p a b) t y z = short q t y z-short p t y z := by
  have hi (q) (hq : R2 q) : IntegrableOn (channel q t y) (Icc 0 (1-t-y-z)) :=
    R1.int (f:=channel q t y) (fun hu => channel_reg hq (BFn.const _) (BFn.const _) hu) _ _
  unfold short
  rw [← integral_sub (hi q hq) (hi p hp)]
  exact setIntegral_congr_fun measurableSet_Icc fun u _ => by unfold channel;rw [mul_sub]

lemma Profile.error_eq (hq : Profile q) (t y z : ℝ) :
    discrepancy q t y z = flux (Mk_val 3) (fun a b => q a b-small a b) t y z +
      (Mk_val 3-target)*channel small t y z := by
  unfold discrepancy flux
  rw [short_sub hq.reg small_reg,short_sub hq.reg small_reg]
  unfold channel;ring

lemma Profile.error_size (hq : Profile q) (h : solid t y z) :
    |discrepancy q t y z| ≤ 5*(1-t)*tol := by
  rw [hq.error_eq]
  refine (abs_add_le _ _).trans ?_
  have h₁ := flux_bound tol_nn hq.error h norm_safe
  have h₂ := mul_le_mul_of_nonneg_left (channel_bound small_bound h) (abs_nonneg (Mk_val 3-target))
  rw [abs_mul]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left norm_error (sub_nonneg.mpr h.first_mem.2)]

lemma Profile.error_change (hq : Profile q) (h : solid t y z) :
    |discrepancy q t y z-discrepancy q 0 y z| ≤ 7*t*tol := by
  rw [hq.error_eq,hq.error_eq,add_sub_add_comm]
  have hd : (Mk_val 3-target)*channel small t y z-(Mk_val 3-target)*channel small 0 y z =
      -(Mk_val 3-target)*small y z*t := by unfold channel;ring
  rw [hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg h.1]
  have h₁ := flux_change hq.reg_error tol_nn hq.error h norm_safe
  have h₂ := (mul_le_mul_of_nonneg_left (small_bound h.yz) (abs_nonneg (Mk_val 3-target))).trans
    norm_error
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ h.1]

lemma Profile.flux_size (hq : Profile q) (h : solid t y z) :
    |flux (Mk_val 3) q t y z| ≤ 42*t := by
  have hh := flux_change hq.reg (by norm_num) hq.bounded h norm_safe
  rw [hq.flux_zero h.yz,sub_zero] at hh
  linarith only [hh]

end
end MaynardTaoAnalytic.Quartic

