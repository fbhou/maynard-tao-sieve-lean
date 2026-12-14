module

public import MaynardTaoAnalytic.WaveError
public import MaynardTaoAnalytic.InteractionError

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Transfer the Gram estimate from a polynomial to the exact
profile. The discontinuity of the integration region contributes
only on a shell of volume at most half its thickness. -/
open Set Relative

def deltaWave (q : Binary) (t x y z : ℝ) := rest q t x y z-rest small t x y z

variable {q : Binary} {t x y z : ℝ}

lemma delta_reg (hq : R2 q) : R4 (deltaWave q) :=
  fun ht hx hy hz => (rest_reg hq ht hx hy hz).sub (rest_reg small_reg ht hx hy hz)

lemma Profile.centered_wave (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1)
    (h : solid x y z) (hl : x+y+z ≤ 1-t) :
    |waveDiff q t x y z-centerWeight t*waveDiff q 0 x y z| ≤ 33*t*(1-t)*tol := by
  have hr := sub_nonneg.mpr ht.2
  have hv := tol_nn
  have h₁ : |waveDiff q t x y z-centerWeight t*waveDiff q 0 x y z| ≤ 27*t*tol := by
    rw [show waveDiff q t x y z-centerWeight t*waveDiff q 0 x y z =
      (waveDiff q t x y z-waveDiff q 0 x y z)+(1-centerWeight t)*waveDiff q 0 x y z by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [hq.wave_variation ht.1 h,
      mul_le_mul (center_lip ht) (hq.wave_zero h) (abs_nonneg _) (by linarith [ht.1])]
  have h₂ : |waveDiff q t x y z-centerWeight t*waveDiff q 0 x y z| ≤ 6*(1-t)*tol := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [hq.wave_size ht h hl,mul_le_mul (center_bound ht) (hq.wave_zero h)
      (abs_nonneg _) (sq_nonneg _),mul_nonneg (mul_nonneg ht.1 hr) hv]
  linarith only [mul_le_mul_of_nonneg_right h₁ hr,mul_le_mul_of_nonneg_left h₂ ht.1]

lemma two_sq {a c u v : ℝ} (ha : |a| ≤ u) (hc : |c| ≤ v) :
    (a-c)^2 ≤ 2*v^2+2*u^2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg (a+c)]

def shellA (t : ℝ) := 2*(300*t*(1-t)^2*tol)^2
def shellB (t : ℝ) := 2*(33*t*(1-t)*tol)^2
def shellC (t : ℝ) := 2*(3*(1-t)^2*tol)^2

lemma Profile.wave_point (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) (h : solid x y z) :
    deltaWave q t x y z^2 ≤ shellA t+shellC t+
      cut (1-t) (fun _ _ _ => shellB t-shellC t) x y z := by
  have hh := hq.lift_error ht h
  by_cases hl : x+y+z ≤ 1-t
  · have he : deltaWave q t x y z =
        (waveDiff q t x y z-centerWeight t*waveDiff q 0 x y z) -
        (liftSum q (fitted t) x y z-liftSum small (fitted t) x y z) := by
      simp only [deltaWave,rest,subtractor,truncated,ite_eq_left hl,waveDiff];ring
    rw [he,cut,ite_eq_left hl]
    exact (two_sq (hq.centered_wave ht h hl) hh).trans_eq (by unfold shellA shellB shellC;ring)
  have he : deltaWave q t x y z =
      -(centerWeight t*waveDiff q 0 x y z) -
      (liftSum q (fitted t) x y z-liftSum small (fitted t) x y z) := by
    simp only [deltaWave,rest,subtractor,truncated,ite_eq_right hl,waveDiff];ring
  have hu : |-(centerWeight t*waveDiff q 0 x y z)| ≤ 3*(1-t)^2*tol := by
    rw [abs_neg,abs_mul]
    exact (mul_le_mul (center_bound ht) (hq.wave_zero h) (abs_nonneg _) (sq_nonneg _)).trans_eq
      (by ring)
  rw [he,cut,ite_eq_right hl,add_zero]
  exact two_sq hu hh

lemma shell_total (ht : t ∈ Icc (0:ℝ) 1) :
    (shellA t+shellC t)*1^3/6+(shellB t-shellC t)*(1-t)^3/6 ≤ (1/1000)^2*cost t := by
  have hr := sub_nonneg.mpr ht.2
  have ha : 1-(1-t)^3 ≤ 3*t := by
    linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-t by linarith [ht.2])]
  have hb : t^2 ≤ t := by nlinarith [ht.1,ht.2]
  have hc : t^2*(1-t) ≤ t := (mul_le_of_le_one_right (sq_nonneg t)
    (sub_le_self _ ht.1)).trans hb
  have he := pow_nonneg hr 4
  refine le_trans (b:=(1/1000)^2*(t*(1-t)^4)) ?_ (mul_le_mul_of_nonneg_left (cost_lower ht) (sq_nonneg _))
  unfold shellA shellB shellC tol
  linarith only [mul_le_mul_of_nonneg_right ha he,mul_le_mul_of_nonneg_right hb he,
    mul_le_mul_of_nonneg_right hc he,mul_nonneg ht.1 he]

theorem Profile.wave_integral (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) :
    cone 1 (fun x y z => deltaWave q t x y z^2) ≤ (1/1000)^2*cost t := by
  have hf : R3 (fun x y z => deltaWave q t x y z^2) :=
    fun hx hy hz => (delta_reg hq.reg (BFn.const _) hx hy hz).sq
  let f := cut (1-t) (fun _ _ _ => shellB t-shellC t)
  have hi : R3 f := Gram.cone_reg_cut (R:=1-t) (f:=fun _ _ _ => shellB t-shellC t) (r3_const _)
  have hj : R3 (fun x y z => shellA t+shellC t+f x y z) :=
    fun hx hy hz => (BFn.const _).add (hi hx hy hz)
  refine (cone_mono (g:=fun x y z => shellA t+shellC t+f x y z) hf hj (R:=1)
    (fun x y z hx hy hz hs => hq.wave_point ht ⟨hx,hy,hz,hs⟩)).trans ?_
  rw [cone_add (r3_const _) hi,cone_const zero_le_one]
  unfold f
  rw [cone_cut _ (sub_le_self _ ht.1) le_rfl,cone_const (sub_nonneg.mpr ht.2)]
  exact shell_total ht

end
end MaynardTaoAnalytic.Quartic

