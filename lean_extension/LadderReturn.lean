module

public import LadderPrice

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite-dimensional lower bound for every hard profile. -/
variable {n : ℕ} {a η R : ℝ} {U : Profile}

theorem return_trial (hu : Sectors a R U) (h : Room (n+1:ℕ) R a η) :
    let d := log (n+1:ℕ)+log a-2*η
    size (along d U (remove U)) ≤
      Mk_val (n+1)*((R+log (n+1:ℕ)+log a-1+3*η)*size U) := by
  intro d
  have ha (j : ℕ) (hj : j ≤ n) (hjR : (j:ℝ)*a ≤ R) :
      d ≤ √(↑(n+1-j:ℕ):ℝ)*gain a η (leaf a (↑(n+1:ℕ):ℝ)⁻¹) := by
    rw [Nat.cast_sub (Nat.le_succ_of_le hj)]
    exact h.afford (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ_of_le hj)) hjR
  refine (dressing hu (leaf_seed h.cut (inv_pos.mpr h.dim)) h.small
    (sub_nonneg.mpr h.height) h.fit ha).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith only [h.bill]) (size_nn U))
    (Mk_val_nonneg _)

def center (n : ℕ) := Mk_val n - log n
def score (a R : ℝ) (U : Profile) := 1+log a+2*prod U (remove U)-R
def spread (U : Profile) := size (remove U)-prod U (remove U)^2

lemma spread_nn (hu : Sectors a R U) (hs : size U = 1) : 0 ≤ spread U :=
  sub_nonneg.mpr (prod_square hu hu.del hs)

theorem return_unit (hu : Sectors a R U) (hs : size U = 1) (h : Room n R a η) :
    spread U ≤ Mk_val n * (center n - score a R U + 7*η) := by
  cases n with
  | zero => have hz := h.dim;norm_num at hz
  | succ n =>
    have hx := return_trial hu h
    dsimp only at hx
    rw [size_along hu hu.del,hs] at hx
    unfold spread center score
    linarith only [hx,sq_nonneg (log (n+1:ℕ)+log a-2*η+prod U (remove U)-Mk_val (n+1))]

theorem return_full (hu : Sectors a R U) (h : Room n R a η) (hm : 0 < Mk_val n) :
    2*prod U (remove U) ≤ (center n-1-log a+R+7*η)*size U := by
  cases n with
  | zero => have hz := h.dim;norm_num at hz
  | succ n =>
    have hx := return_trial hu h
    dsimp only at hx
    rw [size_along hu hu.del] at hx
    have hi := size_nn (along (log (n+1:ℕ)+log a-2*η-Mk_val (n+1)) U (remove U))
    rw [size_along hu hu.del] at hi
    unfold center
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [hi,hx]

lemma base_small : -1 ≤ sieveConstant := by
  linarith only [sieveConstant_spec.1.1,Real.eulerMascheroniConstant_lt_two_thirds]

lemma lower_norm (n : ℕ) (hn : 0 < n) : log n - 1 ≤ Mk_val n := by
  linarith only [sieveConstant_spec.2.2 n hn,base_small]

lemma center_bounds (hn : 0 < n) : sieveConstant ≤ center n ∧ center n ≤ 1 := by
  unfold center
  constructor <;> linarith only [sieveConstant_spec.2.2 n hn,universal_top hn]

end
end XorOpenProblems.Ladder
