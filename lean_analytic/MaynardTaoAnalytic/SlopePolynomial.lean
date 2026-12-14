module

public import MaynardTaoAnalytic.PlaneRange
public import MaynardTaoAnalytic.HalfIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A degree-five rational upper bound for the derivative kernel.
Only inequalities of one variable on the closed unit interval enter. -/
open Set Certificate
namespace DerivBound

def denom (a x : ℝ) := (a+x)^2*(a+1-x)
def envelope := RP.make [4871129,-19549082,50816204,-74664774,56632551,-16730443] 1000000
def polyD (a : ℤ) := (RP.frac a 1000+RP.X)^2*(RP.frac a 1000+1-RP.X)
def integralP :=
  RP.make (0::Quartic.Grid.integrateZ 720 0 envelope.num) 720000000

lemma test_lo : (envelope*polyD 385-1).nonneg 6 = true := by decide +kernel
lemma test_hi : (9*RP.X-5*polyD 387*integralP).nonneg 6 = true := by decide +kernel

lemma denom_val (a : ℤ) (t : ℝ) : (polyD a).ev t = denom (a/1000) t := by
  rw [polyD,RP.ev_mul,RP.ev_pow,RP.ev_add,RP.ev_sub,RP.ev_add,RP.ev_one,RP.ev_frac _ (by decide),RP.ev_X]
  unfold denom;push_cast;rfl

lemma positive {a t : ℝ} (ha : 0 < a) (ht : t ∈ I) : 0 < denom a t := by
  have h := add_pos_of_pos_of_nonneg ha ht.1
  have h' : 0 < a+1-t := by linarith [ht.2]
  exact mul_pos (sq_pos_of_pos h) h'

lemma mono {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ I) :
    denom a t ≤ denom b t := by
  have ht' := ht.1
  unfold denom
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by linarith) (by linarith [ht.2]) (sq_nonneg _)

lemma lower {a x : ℝ} (ha : 385/1000 ≤ a) (hx : x ∈ I) :
    1 ≤ envelope.ev x*denom a x := by
  have h := RP.le test_lo hx
  rw [RP.ev_one,RP.ev_mul,denom_val] at h
  push_cast at h
  have h₀ := positive (by norm_num : (0:ℝ)<385/1000) hx
  have h₁ : 0 ≤ envelope.ev x :=
    nonneg_of_mul_nonneg_left (zero_le_one.trans h) h₀
  exact h.trans (mul_le_mul_of_nonneg_left (mono (by norm_num) ha hx) h₁)

lemma average {x : ℝ} (hx : x ∈ I) :
    integralP.ev x = ∫ t in Icc (0:ℝ) x,envelope.ev t := by
  have hd : ∀ j < 0+envelope.num.length, j+1 ∣ 720 := by
    intro j hj
    change j < 6 at hj
    interval_cases j <;> decide
  have he := Quartic.Grid.integrateZ_val envelope.num _ _ hx.1 hd
  rw [integralP,RP.make_val _ (by decide),Z.val,Int.cast_zero,zero_add]
  have hs : envelope.den = 1000000 := by decide
  simp only [RP.ev,hs,integral_div]
  simp only [pow_zero,one_mul,zero_add,pow_one] at he
  push_cast at *
  linarith only [he]

lemma upper {a x : ℝ} (ha : 385/1000 ≤ a) (ha' : a ≤ 387/1000) (hx : x ∈ I) :
    5*denom a x*integralP.ev x ≤ 9*x := by
  have h := RP.le test_hi hx
  rw [RP.ev_mul,RP.ev_mul,RP.ev_nat,denom_val,RP.ev_mul,RP.ev_nat,RP.ev_X] at h
  push_cast at h
  have ha₀ : 0 < a := by linarith
  have hi : 0 ≤ integralP.ev x := by
    rw [average hx]
    exact setIntegral_nonneg measurableSet_Icc fun t ht =>
      nonneg_of_mul_nonneg_left (zero_le_one.trans (lower ha
        (show t ∈ I from ⟨ht.1,ht.2.trans hx.2⟩))) (positive ha₀ ⟨ht.1,ht.2.trans hx.2⟩)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mono ha₀ ha' hx)
    (by norm_num : (0:ℝ) ≤ 5)) hi).trans h

end DerivBound

end
end MaynardTaoAnalytic.Low

