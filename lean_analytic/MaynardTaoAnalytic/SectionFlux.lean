module

public import MaynardTaoAnalytic.ThinInterval

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! On a fixed coordinate section the two remaining directions
have an exact ground-state equation at the endpoint. -/
open Set Relative Grid

def short (q : Binary) (t y z : ℝ) := ∫ u in Icc 0 (1-t-y-z),channel q t y u
def flux (m : ℝ) (q : Binary) (t y z : ℝ) :=
  (m-(1-t-y-z))*channel q t y z - (short q t y z+short q t z y)
def residual (m : ℝ) (q : Binary) (t y z : ℝ) :=
  flux m q t y z-m*t*channel q t y z

variable {q : Binary} {m t y z : ℝ}

lemma short_reg (hq : R2 q) : R3 (short q) := by
  intro α _ t y z ht hy hz
  exact bMoving ((((BFn.const _).sub ht).sub hy).sub hz) fun hu =>
    channel_reg hq (ht.comp measurable_fst) (hy.comp measurable_fst) hu

lemma flux_reg (hq : R2 q) (m : ℝ) : R3 (flux m q) := by
  intro α _ t y z ht hy hz
  exact (((BFn.const _).sub ((((BFn.const _).sub ht).sub hy).sub hz)).mul
    (channel_reg hq ht hy hz)).sub ((short_reg hq ht hy hz).add (short_reg hq ht hz hy))

lemma residual_reg (hq : R2 q) (m : ℝ) : R3 (residual m q) :=
  fun ht hy hz => (flux_reg hq m ht hy hz).sub
    (((BFn.const _).mul ht).mul (channel_reg hq ht hy hz))

lemma flux_flip (hs : ∀ y z,q y z=q z y) (m t y z : ℝ) :
    flux m q t y z = flux m q t z y := by
  rw [flux,flux,channel_flip hs,sub_right_comm (1-t)];ring

lemma short_scaled (q : Binary) {a b : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (h : tri a b) :
    short q t ((1-t)*a) ((1-t)*b) =
      (1-t)^2*(1-a-b)*leg (dilated q (1-t)) a b := by
  have hh := (section_point ht h).len
  rw [short,Low.scale_unit _ hh,leg,← integral_const_mul,
    ← integral_const_mul]
  unfold Low.I
  exact setIntegral_congr_fun measurableSet_Icc fun u _ => by
    unfold channel Grid.segment dilated
    rw [show (1-t-(1-t)*a-(1-t)*b)*u=(1-t)*(u*(1-a-b)) by ring]
    ring

lemma rescale_residual (q : Binary) {a b : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (h : tri a b) :
    residual target q t ((1-t)*a) ((1-t)*b) =
      -(1-t)^2*strain (dilated q (1-t)) a b := by
  rw [residual,flux,short_scaled q ht h,short_scaled q ht h.flipped,sub_right_comm (1:ℝ) b a]
  unfold strain step Grid.segment channel dilated
  ring

lemma end_flux (q : Binary) (m : ℝ) (h : tri y z) :
    flux m q 0 y z = (1-y-z)*(m*q y z-step q y z) := by
  have hr := rescale_residual q (t:=0) ⟨le_rfl,zero_le_one⟩ h
  have hd : dilated q 1=q := by funext a b;simp [dilated]
  simp only [sub_zero,one_mul,hd,residual,mul_zero,zero_mul,strain] at hr
  have he : flux m q 0 y z = flux target q 0 y z + (m-target)*(1-y-z)*q y z := by
    unfold flux channel;ring
  rw [he,hr];ring

lemma Profile.flux_zero (hq : Profile q) (h : tri y z) :
    flux (Mk_val 3) q 0 y z = 0 := by rw [end_flux _ _ h,hq.eq h,sub_self,mul_zero]

lemma small_zero (h : tri y z) :
    |flux target small 0 y z| ≤ (1-y-z)/1000000 := by
  rw [end_flux _ _ h,abs_mul,abs_of_nonneg h.base,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (small_residual h) h.base).trans_eq (by ring)

end
end MaynardTaoAnalytic.Quartic

