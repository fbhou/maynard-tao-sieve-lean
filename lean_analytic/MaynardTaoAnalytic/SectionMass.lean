module

public import MaynardTaoAnalytic.MassCertificate

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Translation of the exact moments to the closed family of sections. -/
open Set Certificate Grid

def channel (q : Binary) (t y z : ℝ) := (1-t-y-z)*q y z

lemma channel_reg {q : Binary} (h : R2 q) : R3 (channel q) := by
  intro α _ t y z ht hy hz
  exact ((((Relative.BFn.const _).sub ht).sub hy).sub hz).mul (h hy hz)

lemma channel_flip {q : Binary} (h : ∀ y z,q y z=q z y) (t y z : ℝ) :
    channel q t y z = channel q t z y := by rw [channel,channel,h y z,sub_right_comm (1-t)]

namespace Test

lemma massPoly_val {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    massPoly.ev (1-t) =
      wedge (1-t) (fun y z => (channel small t y z)^2) := by
  have hd : (↑(1000000000000000000000000000000:ℕ) : ℝ) = (digits:ℝ)^2 := by norm_num [digits]
  rw [massPoly,RP.ev_divide _ (by decide),hd,radial_eval (sub_nonneg.mpr h.2) _ _ _ _ size_sq,
    div_eq_mul_inv,← wedge_right]
  apply wedge_congr
  intro a b _ _ _
  simp only [weight2,pow_zero,one_mul,sqArray,times_val,channel,small,trial]
  ring

lemma dR_val (t : ℝ) : dR.ev (1-t) = density t := by
  rw [dR,RP.make_val _ (by decide)]
  norm_num [Z.val,density];ring

theorem section_mass {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    let A := wedge (1-t) (fun y z => (channel small t y z)^2)
    1005/1000*(1-t)^4 ≤ A*density t*(164644/100000) ∧ A ≤ 4*(1-t)^4 := by
  have hr : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hl := RP.le lower_pass hr
  have hu := RP.le upper_pass hr
  rw [RP.ev_mul,RP.ev_frac _ (by decide),RP.ev_pow,RP.ev_X,RP.ev_mul,
    RP.ev_mul,dR_val,massPoly_val h,RP.ev_frac _ (by decide)] at hl
  rw [massPoly_val h,RP.ev_mul,RP.ev_nat,RP.ev_pow,RP.ev_X] at hu
  push_cast at hl
  exact ⟨hl,hu⟩

end Test

end
end MaynardTaoAnalytic.Quartic

