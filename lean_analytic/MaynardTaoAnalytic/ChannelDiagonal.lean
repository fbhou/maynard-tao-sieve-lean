module

public import MaynardTaoAnalytic.GroundSquare
public import MaynardTaoAnalytic.ResidualBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The diagonal is bounded below by the chosen one-dimensional
weight. At a fixed first coordinate the loss in the other two directions
is nonnegative by the pair ground-state identity. -/
open Set Relative

lemma rescaled_flux (m : ℝ) (q : Binary) {t y z : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (h : tri y z) :
    residual m q t ((1-t)*y) ((1-t)*z) =
      (1-t)^2*flux m (dilated q (1-t)) 0 y z := by
  rw [end_flux _ _ h]
  have he : residual m q t ((1-t)*y) ((1-t)*z) =
      residual target q t ((1-t)*y) ((1-t)*z) +
      (1-t)^2*(m-target)*(1-y-z)*dilated q (1-t) y z := by
    unfold residual flux channel dilated;ring
  rw [he,rescale_residual _ ht h,strain]
  ring

variable {q : Binary} {t : ℝ}

lemma Profile.section_positive (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ wedge (1-t) (fun y z => channel q t y z*residual (Mk_val 3) q t y z) := by
  let p := dilated q (1-t)
  have hp : R2 p := fun hy hz => hq.reg ((BFn.const _).mul hy) ((BFn.const _).mul hz)
  have hs (a b : ℝ) : p a b=p b a := hq.sym _ _
  have hr := sub_nonneg.mpr ht.2
  rw [stretch_wedge _ hr]
  refine mul_nonneg (sq_nonneg _) ?_
  have hh : 0 ≤ (1-t)^3*wedge 1 (fun a b => channel p 0 a b*flux (Mk_val 3) p 0 a b) :=
    mul_nonneg (pow_nonneg hr _) (pair_nonnegative hq hp hs)
  rw [← wedge_scale] at hh
  refine hh.trans_eq (wedge_congr fun x y hx hy hs => ?_)
  rw [rescaled_flux _ _ ht ⟨hx,hy,hs⟩]
  unfold p channel dilated;ring

lemma Profile.channel_close (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) :
    |wedge (1-t) (fun y z => channel q t y z^2)-
      wedge (1-t) (fun y z => channel small t y z^2)| ≤ 7*(1-t)^4*tol := by
  have hr := sub_nonneg.mpr ht.2
  have hf : R2 (fun y z => channel q t y z^2) := fun hy hz => (section_reg hq.reg t hy hz).sq
  have hg : R2 (fun y z => channel small t y z^2) := fun hy hz => (section_reg small_reg t hy hz).sq
  have he : R2 (fun y z => channel q t y z^2-channel small t y z^2) :=
    fun hy hz => (hf hy hz).sub (hg hy hz)
  rw [← wedge_sub hf hg]
  refine (wedge_short (F:=fun y z => channel q t y z^2-channel small t y z^2)
    he hr (C:=(1-t)*tol*(14*(1-t))) ?_).trans_eq (by ring)
  intro a b ha hb hab
  have h₀ : solid t a b := ⟨ht.1,ha,hb,by linarith⟩
  rw [sq_sub_sq,abs_mul]
  have h₁ : |channel q t a b-channel small t a b| ≤ (1-t)*tol := by
    have hh := channel_bound hq.error h₀
    simp only [channel,mul_sub] at hh ⊢
    exact hh
  have h₂ : |channel q t a b+channel small t a b| ≤ 14*(1-t) :=
    (abs_add_le _ _).trans (by linarith only [channel_bound hq.bounded h₀,channel_bound small_bound h₀])
  rw [mul_comm]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hr tol_nn)

theorem Profile.section_range (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) :
    let A := wedge (1-t) (fun y z => channel q t y z^2)
    (1-t)^4 ≤ A*density t*Mk_val 3 ∧ A ≤ 5*(1-t)^4 := by
  obtain ⟨h₁,h₂⟩ := Test.section_mass ht
  have he := abs_le.mp (hq.channel_close ht)
  have hp := density_pos ht
  have hi := (density_range ht).2
  have hm := three_range.1
  have h₀ : 0 ≤ wedge (1-t) (fun y z => channel q t y z^2) :=
    wedge_nonneg fun _ _ _ _ _ => sq_nonneg _
  have h4 : 0 ≤ (1-t)^4 := by positivity
  unfold tol at he
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_right he.1 hp.le,
      mul_le_mul_of_nonneg_left hi h4,
      mul_le_mul_of_nonneg_left hm (mul_nonneg h₀ hp.le),h4]
  linarith only [he.2,h₂,h4]

theorem Profile.diagonal (hq : Profile q) (ht : t ∈ Icc (0:ℝ) 1) :
    cost t ≤ wedge (1-t) (fun y z => channel q t y z*flux (Mk_val 3) q t y z) := by
  have h₁ : R2 (fun y z => channel q t y z*flux (Mk_val 3) q t y z) :=
    fun hy hz => (section_reg hq.reg t hy hz).mul (flux_reg hq.reg _ (BFn.const t) hy hz)
  have h₂ : R2 (fun y z => Mk_val 3*t * channel q t y z^2) :=
    fun hy hz => (BFn.const _).mul (section_reg hq.reg t hy hz).sq
  have hi := hq.section_positive ht
  simp_rw [show ∀ y z,channel q t y z*residual (Mk_val 3) q t y z =
      channel q t y z*flux (Mk_val 3) q t y z - Mk_val 3*t*channel q t y z^2 by
    intro y z;unfold residual;ring] at hi
  rw [wedge_sub h₁ h₂,wedge_scale] at hi
  refine le_trans ?_ (sub_nonneg.mp hi)
  rw [cost,div_le_iff₀ (density_pos ht)]
  linarith only [mul_le_mul_of_nonneg_left (hq.section_range ht).1 ht.1]

end
end MaynardTaoAnalytic.Quartic

