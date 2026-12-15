module

public import KyInactive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The window has a continuous cutoff. Its normalization is kept
explicit, and only its total weighted cost enters the proof. -/

def phi (B z : ℝ) := max 0 ((1+max z 0)⁻¹^2 - (1+B)⁻¹^2)
def rho (B : ℝ) := ∫ z in Icc (0:ℝ) (2*B),phi B z ^ 2
def first (B : ℝ) := ∫ z in Icc (0:ℝ) (2*B),z*phi B z ^ 2
def overlap (B : ℝ) := ∫ z in Icc (0:ℝ) (2*B),phi B z/(1+z)

variable {B x y : ℝ}

@[fun_prop] lemma phi_cont (B : ℝ) : Continuous (phi B) := by
  have h (z : ℝ) : 1+max z 0 ≠ 0 := by
    have := le_max_right z 0
    linarith
  unfold phi
  fun_prop (disch:=apply h)

lemma phi_nn (B x : ℝ) : 0 ≤ phi B x := le_max_left _ _

lemma phi_le (B : ℝ) (hx : 0 ≤ x) :
    phi B x ≤ (1+x)⁻¹^2 := by
  rw [phi,max_eq_left hx]
  exact max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

lemma phi_one (B x : ℝ) : phi B x ≤ 1 := by
  have h : 0 ≤ max x 0 := le_max_right _ _
  have hu : (1+max x 0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right h)
  exact max_le zero_le_one ((sub_le_self _ (sq_nonneg _)).trans
    (pow_le_one₀ (by positivity) hu))

lemma phi_bdd (B : ℝ) : BFn (phi B) :=
  ⟨(phi_cont B).measurable,1,zero_le_one,fun x => by rw [abs_of_nonneg (phi_nn _ _)];apply phi_one⟩

lemma phi_zero (hb : 0 ≤ B) (hx : B ≤ x) : phi B x = 0 := by
  rw [phi,max_eq_left (hb.trans hx),max_eq_left]
  exact sub_nonpos.mpr (pow_le_pow_left₀ (by have := hb.trans hx;positivity)
    (inv_anti₀ (by positivity) (add_le_add_right hx 1)) _)

lemma recip_lip (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+x)⁻¹^2-(1+y)⁻¹^2 ≤ 2*|x-y| := by
  have h : (1+x)⁻¹-(1+y)⁻¹ ≤ |x-y| := by
    rw [inv_sub_inv (by positivity) (by positivity),div_le_iff₀ (by positivity)]
    have hu : 1 ≤ (1+x)*(1+y) := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right hx) (le_add_of_nonneg_right hy)
    linarith only [neg_le_abs (x-y),mul_le_mul_of_nonneg_left hu (abs_nonneg (x-y))]
  have h₁ := inv_le_one_of_one_le₀ (show 1 ≤ 1+x from le_add_of_nonneg_right hx)
  have h₂ := inv_le_one_of_one_le₀ (show 1 ≤ 1+y from le_add_of_nonneg_right hy)
  rw [sq_sub_sq]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (1+x)⁻¹+(1+y)⁻¹ by positivity),
    mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg (x-y))]

lemma phi_lip (B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |phi B x-phi B y| ≤ 2*|x-y| := by
  have h (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      phi B u-phi B v ≤ 2*|u-v| := by
    rw [phi,max_eq_left hu,sub_le_iff_le_add]
    apply max_le (add_nonneg (by positivity) (phi_nn _ _))
    rw [phi,max_eq_left hv]
    linarith only [recip_lip hu hv,le_max_right (0:ℝ) ((1+v)⁻¹^2-(1+B)⁻¹^2)]
  exact abs_sub_le_iff.mpr ⟨h x y hx hy,by rw [abs_sub_comm];exact h y x hy hx⟩

end
end XorOpenProblems.Ky
