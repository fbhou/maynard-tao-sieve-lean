module

public import MaynardTaoAnalytic.FluxError

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Transfer to the exact residual. Keep one factor of the section
position and one of the remaining length throughout. -/
open Set Relative

variable {q : Binary} {t y z : ℝ}

lemma edge_decay {a b : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : |a| ≤ 5*(1-t)*tol) (hb : |b| ≤ 5*tol) (hc : |a-b| ≤ 7*t*tol) :
    |a-(1-t)^2*b| ≤ 27*t*(1-t)*tol := by
  have hr := sub_nonneg.mpr ht.2
  have h₁ : 0 ≤ 1-(1-t)^2 := by nlinarith [ht.1,ht.2]
  have hl : |a-(1-t)^2*b| ≤ 17*t*tol := by
    rw [show a-(1-t)^2*b=a-b+(1-(1-t)^2)*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg h₁]
    linarith only [hc,mul_le_mul_of_nonneg_left hb h₁,mul_nonneg (sq_nonneg t) tol_nn]
  have hu : |a-(1-t)^2*b| ≤ 10*(1-t)*tol := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg (1-t))]
    linarith only [ha,mul_le_mul_of_nonneg_left hb (sq_nonneg (1-t)),
      mul_nonneg (mul_nonneg ht.1 hr) tol_nn]
  linarith only [mul_le_mul_of_nonneg_left hl hr,mul_le_mul_of_nonneg_left hu ht.1]

lemma Profile.residual_change (hq : Profile q) (h : solid t y z) :
    |slackError q t y z-(1-t)^2*slackError q 0 y z| ≤ 30*t*(1-t)*tol := by
  have ht := sub_nonneg.mpr h.first_mem.2
  have h₀ : solid 0 y z := ⟨le_rfl,h.2.1,h.2.2.1,by linarith [h.yz.2.2]⟩
  have hb : |discrepancy q 0 y z| ≤ 5*tol := by simpa using hq.error_size h₀
  have hh := edge_decay h.first_mem (hq.error_size h) hb (hq.error_change h)
  have he : slackError q t y z-(1-t)^2*slackError q 0 y z =
      discrepancy q t y z-(1-t)^2*discrepancy q 0 y z -
      t*(Mk_val 3 * channel (fun u v => q u v-small u v) t y z+
        (Mk_val 3-target)*channel small t y z) := by
    unfold slackError residual discrepancy channel;ring
  have h₁ := mul_le_mul_of_nonneg_left (channel_bound hq.error h) (abs_nonneg (Mk_val 3))
  have h₂ := mul_le_mul_of_nonneg_left (channel_bound small_bound h) (abs_nonneg (Mk_val 3-target))
  have h₃ : |Mk_val 3| ≤ 2 := by rw [abs_le]; constructor <;> linarith [norm_safe]
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg h.1]
  have ht' := mul_le_mul_of_nonneg_left
    (abs_add_le (Mk_val 3 * channel (fun u v => q u v-small u v) t y z)
      ((Mk_val 3-target)*channel small t y z)) h.1
  simp only [abs_mul] at ht'
  linarith only [hh,ht',mul_le_mul_of_nonneg_left h₁ h.1, mul_le_mul_of_nonneg_left h₂ h.1,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg (mul_nonneg h.1 ht) tol_nn),
    mul_le_mul_of_nonneg_left norm_error (mul_nonneg h.1 ht)]

lemma Profile.transfer (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) (h : tri y z) :
    |residual (Mk_val 3) q t ((1-t)*y) ((1-t)*z) + (1-t)^2*displacement (1-t) y z| ≤
      30*t*(1-t)*tol := by
  have hs := section_point ht h
  have hh := hq.residual_change hs
  have he : residual target small 0 ((1-t)*y) ((1-t)*z) =
      -strain small ((1-t)*y) ((1-t)*z) := by
    rw [residual,end_flux _ _ hs.yz,strain];ring
  unfold slackError at hh
  rw [rescale_residual _ ht h,he,
    show residual (Mk_val 3) q 0 ((1-t)*y) ((1-t)*z) = 0 by
      rw [residual,hq.flux_zero hs.yz];ring] at hh
  unfold displacement
  convert hh using 2
  ring

end
end MaynardTaoAnalytic.Quartic

