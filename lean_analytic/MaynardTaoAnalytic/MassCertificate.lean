module

public import MaynardTaoAnalytic.ArrayMoments

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Weight and normalization for the one-variable energy. -/
open Certificate
namespace Grid

def sep : Z.Poly → Z.Poly → Table
  | _,[] => []
  | p,a::v => Z.scale a p::sep p v

lemma sep_val (x y : ℝ) (p v : Z.Poly) : val x y (sep p v) = Z.val x p*Z.val y v := by
  induction v with
  | nil => simp [sep,val,Z.val]
  | cons a v ih => rw [sep,val,Z.val,Z.val_scale,ih];ring

end Grid

def density (t : ℝ) := (617-455*t)/1000
def cost (t : ℝ) := t*(1-t)^4/density t

lemma density_range {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    162/1000 ≤ density t ∧ density t ≤ 617/1000 := by
  unfold density;constructor <;> linarith [ht.1,ht.2]
lemma density_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < density t := lt_of_lt_of_le (by norm_num) (density_range ht).1
lemma cost_nn {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ cost t := div_nonneg (mul_nonneg ht.1 (by positivity)) (density_pos ht).le
lemma cost_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < cost t := by
  have := ht.1
  have : 0 < 1-t := sub_pos.mpr ht.2
  exact div_pos (by positivity) (density_pos ⟨ht.1.le,ht.2.le⟩)

namespace Test
open Grid

def sqArray : Table := times coarse coarse
def massPoly := (radial 90 0 0 2 sqArray).divide 1000000000000000000000000000000
def dR : RP := RP.make [162,455] 1000
def lower : RP := (massPoly*dR)*RP.frac 164644 100000 - RP.frac 1005 1000 * RP.X^4
def upper : RP := 4*RP.X^4 - massPoly

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

lemma size_sq : sqArray.length+width sqArray ≤ 90+1 := by decide +kernel
lemma lower_pass : lower.nonneg 5 = true := by decide +kernel
lemma upper_pass : upper.nonneg 5 = true := by decide +kernel

end Test

end
end MaynardTaoAnalytic.Quartic

