module

public import MaynardTaoAnalytic.JointError

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! In the flux term only the polynomial needs a slope estimate.
The exact endpoint flux vanishes, removing the corresponding derivative. -/
open Set Relative

def recoilRow (q : Binary) (s t z : ℝ) :=
  channel q s t z*flux (Mk_val 3) q t s z - channel small s t z*flux target small t s z
def recoilError (q : Binary) (s t : ℝ) :=
  ∫ z in Icc 0 (1-s-t),recoilRow q s t z

variable {q : Binary} {s t z : ℝ}

lemma recoil_reg (hq : R2 q) (s t : ℝ) : R1 (recoilRow q s t) :=
  fun hz => ((channel_line hq s t hz).mul (flux_reg hq _ (BFn.const t) (BFn.const s) hz)).sub
    ((channel_line small_reg s t hz).mul (flux_reg small_reg _ (BFn.const t) (BFn.const s) hz))

lemma recoil_identity (hq : R2 q) (s t : ℝ) :
    recoilError q s t = recoil (Mk_val 3) q s t - recoil target small s t := by
  have hi (p : Binary) (hr : R2 p) (m : ℝ) :
      IntegrableOn (fun z => channel p s t z*flux m p t s z) (Icc 0 (1-s-t)) := by
    apply R1.int
    exact fun hz => (channel_line hr s t hz).mul (flux_reg hr m (BFn.const t) (BFn.const s) hz)
  exact integral_sub (hi q hq _) (hi small small_reg _)

lemma Profile.recoil_initial (hq : Profile q) (h : tri s z) :
    |recoilRow q s 0 z| ≤ 2*(1-s)^2*tol := by
  have hs : solid s 0 z := ⟨h.1,le_rfl,h.2.1,by linarith [h.2.2]⟩
  have hp := sub_nonneg.mpr hs.first_mem.2
  rw [recoilRow,hq.flux_zero h,mul_zero,zero_sub,abs_neg,abs_mul]
  have hf := (small_zero h).trans (show (1-s-z)/1000000 ≤ (1-s)/1000000 by linarith [h.2.1])
  refine (mul_le_mul (channel_bound small_bound hs) hf (abs_nonneg _)
    (by positivity)).trans ?_
  unfold tol;linarith only [sq_nonneg (1-s)]

lemma poly_change (h : solid s t z) :
    |channel small s t z-channel small s 0 z| ≤ 41*t := by
  have he : channel small s t z-channel small s 0 z =
      (1-s-t-z)*(small z t-small z 0)-t*small 0 z := by
    rw [channel,channel,small_flip z t,small_flip z 0];ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h.len,abs_of_nonneg h.2.1]
  have hh := mul_le_mul_of_nonneg_left (small_slope h.yz.flipped) h.len
  have hu := mul_le_mul_of_nonneg_left (small_bound (tri.flipped
    (show tri z 0 from ⟨h.2.2.1,le_rfl,by linarith [h.xz.2.2,h.1]⟩))) h.2.1
  linarith only [hh,hu,mul_le_mul_of_nonneg_right
    (show 1-s-t-z ≤ 1 by linarith [h.len_le,h.1]) h.2.1]

lemma Profile.recoil_variation (hq : Profile q) (h : solid s t z) :
    |recoilRow q s t z-recoilRow q s 0 z| ≤ 100*(1-s)*t*tol := by
  have hp := sub_nonneg.mpr h.first_mem.2
  have hv := tol_nn
  have he : recoilRow q s t z-recoilRow q s 0 z =
      channel (fun a b => q a b-small a b) s t z*flux (Mk_val 3) q t s z +
      channel small s t z*(discrepancy q t s z-discrepancy q 0 s z) +
      (channel small s t z-channel small s 0 z)*discrepancy q 0 s z := by
    unfold recoilRow discrepancy
    rw [hq.flux_zero h.xz]
    unfold channel;ring
  have hl : |discrepancy q 0 s z| ≤ (1-s)*tol/5 := by
    rw [discrepancy,hq.flux_zero h.xz,zero_sub,abs_neg]
    exact (small_zero h.xz).trans (by unfold tol;linarith [h.2.2.1])
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul]
  linarith only [mul_le_mul (channel_bound hq.error h) (hq.flux_size h.rev)
    (abs_nonneg _) (by positivity),mul_le_mul (channel_bound small_bound h)
    (hq.error_change h.rev) (abs_nonneg _) (by positivity),
    mul_le_mul (poly_change h) hl (abs_nonneg _) (by linarith [h.2.1]),
    mul_nonneg (mul_nonneg hp h.2.1) hv]

lemma Profile.recoil_zero (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) :
    |recoilError q s 0| ≤ 2*(1-s)^2*tol := by
  rw [recoilError,sub_zero]
  refine (row_abs (sub_nonneg.mpr hs.2) (C:=2*(1-s)^2*tol) ?_).trans
    (mul_le_of_le_one_left (by have := tol_nn;positivity) (sub_le_self _ hs.1))
  intro z hz;exact hq.recoil_initial ⟨hs.1,hz.1,by linarith [hz.2]⟩

lemma Profile.recoil_change (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    |recoilError q s t-recoilError q s 0| ≤ 102*(1-s)^2*t*tol := by
  have hh := sub_nonneg.mpr hs.2
  have ht' := tol_nn
  rw [recoilError,recoilError,sub_zero]
  refine (change_interval (recoil_reg hq.reg s 0) (recoil_reg hq.reg s t) hh ht
    (by positivity : 0 ≤ 2*(1-s)^2*tol) (by positivity : 0 ≤ 100*(1-s)*t*tol)
    (fun _ hz => hq.recoil_initial ⟨hs.1,hz.1,by linarith [hz.2]⟩)
    (fun _ hz => hq.recoil_variation ⟨hs.1,ht,hz.1,by linarith [hz.2]⟩)).trans_eq (by ring)

end
end MaynardTaoAnalytic.Quartic

