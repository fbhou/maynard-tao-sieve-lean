module

public import MaynardTaoAnalytic.GramRecovery

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The lift removed from the wave has a double zero at radius
zero and a simple zero at radius one. -/
open Set Relative Certificate

namespace Gram

lemma gPoly_check (i : ℕ) (h : i ≤ 2) :
    ((33:RP)-gPoly i).nonneg 8 = true ∧ (gPoly i-(-33)).nonneg 8 = true := by
  interval_cases i <;> decide +kernel

lemma g_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : ℕ) (h : i ≤ 2) :
    |(g i).ev t| ≤ t*(1-t)^2*33 := by
  have hh := gPoly_check i h
  have ha := RP.le hh.1 ht
  have hb := RP.le hh.2 ht
  rw [RP.ev_nat] at ha;rw [RP.ev_neg,RP.ev_nat] at hb
  push_cast at ha hb
  rw [g,RP.ev_mul,RP.ev_mul,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X,
    abs_mul,abs_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hb,ha⟩) (mul_nonneg ht.1 (sq_nonneg _))

end Gram

variable {q : Binary} {t x y z : ℝ}

lemma fitted_bound (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    |fitted t x| ≤ 100*t*(1-t)^2 := by
  have hi (i : ℕ) (h : i ≤ 2) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
      |(Gram.g i).ev t * v| ≤ t*(1-t)^2*33 := by
    rw [abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv').trans (Gram.g_bound ht i h)
  unfold fitted
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [Gram.g_bound ht 0 (by decide),hi 1 (by decide) hx.1 hx.2,
    hi 2 (by decide) (sq_nonneg x) (by nlinarith [hx.1,hx.2]),mul_nonneg ht.1 (sq_nonneg (1-t))]

lemma Profile.channel_delta (hq : Profile q) (h : solid t y z) :
    |channel q t y z-channel small t y z| ≤ (1-t)*tol := by
  have he := channel_bound hq.error h
  simp only [channel,mul_sub] at he ⊢
  exact he

lemma Profile.lift_error (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) (h : solid x y z) :
    |liftSum q (fitted t) x y z-liftSum small (fitted t) x y z| ≤ 300*t*(1-t)^2*tol := by
  have hi (x y z : ℝ) (hx : solid x y z) :
      |liftRow q (fitted t) x y z-liftRow small (fitted t) x y z| ≤ 100*t*(1-t)^2*tol := by
    have hp := mul_le_of_le_one_left tol_nn (sub_le_self (1:ℝ) hx.1)
    have hv := ht.1
    rw [liftRow,liftRow,← mul_sub,abs_mul]
    exact mul_le_mul (fitted_bound ht hx.first_mem) ((hq.channel_delta hx).trans hp)
      (abs_nonneg _) (by positivity)
  unfold liftSum turns
  rw [add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hi _ _ _ h,hi _ _ _ h.turn,hi _ _ _ h.turn.turn]

def waveDiff (q : Binary) (t x y z : ℝ) := wave q t x y z-wave small t x y z

lemma Profile.wave_size (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1)
    (h : solid x y z) (hl : x+y+z ≤ 1-t) :
    |waveDiff q t x y z| ≤ 3*(1-t)*tol := by
  unfold waveDiff wave
  rw [add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hq.channel_delta (show solid t y z from
      ⟨ht.1,h.2.1,h.2.2.1,by linarith [h.1]⟩),
    hq.channel_delta (show solid t x z from ⟨ht.1,h.1,h.2.2.1,by linarith [h.2.1]⟩),
    hq.channel_delta (show solid t x y from ⟨ht.1,h.1,h.2.1,by linarith [h.2.2.1]⟩)]

lemma Profile.wave_zero (hq : Profile q) (h : solid x y z) : |waveDiff q 0 x y z| ≤ 3*tol := by
  simpa only [sub_zero,mul_one] using hq.wave_size (t:=0) ⟨le_rfl,zero_le_one⟩ h
    (by simpa using h.2.2.2)

lemma Profile.wave_variation (hq : Profile q) (ht : 0 ≤ t) (h : solid x y z) :
    |waveDiff q t x y z-waveDiff q 0 x y z| ≤ 3*t*tol := by
  have he : waveDiff q t x y z-waveDiff q 0 x y z =
      -t*((q y z-small y z)+(q x z-small x z)+(q x y-small x y)) := by
    unfold waveDiff wave channel;ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg ht]
  have hh := (abs_add_le (q y z-small y z+(q x z-small x z)) (q x y-small x y)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hu : |(q y z-small y z)+(q x z-small x z)+(q x y-small x y)| ≤ 3*tol := by
    linarith only [hh,hq.error h.yz,hq.error h.xz,hq.error h.xy]
  exact (mul_le_mul_of_nonneg_left hu ht).trans_eq (by ring)

end
end MaynardTaoAnalytic.Quartic

