module

public import KyBox

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Projective coordinates for two distinct insertions. All formulas
are used only in the indicated small square. -/
def ins (u v : ℝ) := u*(1-v)/(1-u*v)
def jac (u v : ℝ) := (1-u)*(1-v)/(1-u*v)^3
def remain (u v : ℝ) := 1-ins u v-ins v u

variable {q u v : ℝ}

lemma unit_denom (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    1/2 ≤ 1-u*v ∧ 1-u*v ≤ 1 := by
  have h : v ≤ 1 := by linarith only [hv.2,hq]
  exact ⟨by linarith only [mul_le_of_le_one_right hu.1 h,hu.2,hq],
    sub_le_self _ (mul_nonneg hu.1 hv.1)⟩

lemma denom_pos (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    0 < 1-u*v := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (unit_denom hq hu hv).1

lemma ins_range (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    u/2 ≤ ins u v ∧ ins u v ≤ u := by
  have h := denom_pos hq hu hv
  have h₁ : 1/2 ≤ 1-v := by linarith only [hv.2,hq]
  have h₂ : 1-v ≤ 1-u*v := by
    linarith only [mul_le_of_le_one_left hv.1 (show u ≤ 1 by linarith only [hu.2,hq])]
  rw [ins,le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hu.1,
      mul_le_mul_of_nonneg_left (unit_denom hq hu hv).2 hu.1]
  exact mul_le_mul_of_nonneg_left h₂ hu.1

lemma ins_mem (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    ins u v ∈ Icc 0 q := by
  have h := ins_range hq hu hv
  exact ⟨by linarith only [hu.1,h.1],h.2.trans hu.2⟩

lemma ins_formula (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    1-ins v u = (1-v)/(1-u*v) := by
  have h := denom_pos hq hu hv
  rw [ins,mul_comm v u,eq_div_iff h.ne',sub_mul,div_mul_cancel₀ _ h.ne']
  ring

lemma ins_eq (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    (1-ins v u)*u = ins u v := by
  rw [ins_formula hq hu hv,ins]
  ring

lemma remain_eq (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    remain u v = (1-ins u v)*(1-v) := by
  unfold remain
  linarith only [ins_eq hq hv hu]

lemma remain_alt (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    remain u v = (1-ins v u)*(1-u) := by
  unfold remain
  linarith only [ins_eq hq hu hv]

lemma remain_pos (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    0 < remain u v := by
  unfold remain
  linarith only [(ins_mem hq hu hv).2,(ins_mem hq hv hu).2,hq]

lemma ins_close (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    |ins u v-u| ≤ q^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (ins_range hq hu hv).2)]
  have he := ins_eq hq hu hv
  linarith only [he,mul_le_mul (ins_mem hq hv hu).2 hu.2 hu.1 (hu.1.trans hu.2)]

lemma remain_close (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    |remain u v-(1-u)*(1-v)| ≤ q^2 := by
  rw [remain_eq hq hu hv,←sub_mul,abs_mul,
    show 1-ins u v-(1-u) = -(ins u v-u) by ring,abs_neg,
    abs_of_nonneg (by linarith only [hv.2,hq] : 0 ≤ 1-v)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hv.1)).trans (ins_close hq hu hv)

end
end XorOpenProblems.Ky
