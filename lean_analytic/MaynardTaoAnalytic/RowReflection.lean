module

public import MaynardTaoAnalytic.PackedSlack

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reflect the second variable while keeping each horizontal row
in its integer representation. The intermediate size and width bounds
give an exact evaluation even for negative coefficients. -/
open Certificate
namespace Grid

def prune : Z.Poly → Z.Poly
  | [] => []
  | a::p =>
    let q := prune p
    if q.isEmpty && a=0 then [] else a::q

lemma prune_val (p : Z.Poly) (x : ℝ) : Z.val x (prune p) = Z.val x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [prune,Z.val]
    split
    · rename_i h
      rw [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at h
      rw [h.1] at ih
      rw [h.2,← ih,Z.val];simp
    rw [Z.val,ih]

def shrink : Table → Table
  | [] => []
  | a::p =>
    let q := shrink p
    let v := prune a
    if q.isEmpty && v.isEmpty then [] else v::q

lemma shrink_val (p : Table) (x y : ℝ) : val x y (shrink p)=val x y p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [shrink,val]
    split
    · rename_i h
      rw [Bool.and_eq_true,List.isEmpty_iff,List.isEmpty_iff] at h
      rw [h.1] at ih
      rw [← prune_val,← ih,h.2];simp [val,Z.val]
    rw [val,prune_val,ih]

def widthR : Table → ℕ
  | [] => 0
  | a::p => max a.length (widthR p + 1)

lemma width_shift (p : Table) : width (shiftX p) ≤ width p+1 := by
  induction p with
  | nil => simp [width,shiftX]
  | cons a p ih =>
    rw [shiftX,width,width,List.length_cons];omega

lemma width_scale (p : Table) (a : ℤ) : width (Grid.scale a p)=width p := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [Grid.scale,width,width,len_scale,ih]

lemma widthR_bound (p : Table) : width (reflect p) ≤ widthR p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    have ht := width_shift (reflect p)
    simp only [reflect,slack,shear,width_add,width_scale,width,List.length_nil,widthR]
    omega

def budgetR : Table → ℤ
  | [] => 0
  | a::p => sizeRow a+3*budgetR p

lemma budgetR_bound (p : Table) : size (reflect p) ≤ budgetR p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [reflect,budgetR]
    refine (size_add _ _).trans ?_
    rw [size,size,add_zero]
    exact add_le_add le_rfl ((size_slack _).trans
      (mul_le_mul_of_nonneg_left ih (by decide)))

def fastR (b : ℤ) : Table → Z.Poly
  | [] => []
  | a::p => Z.add [encode b a] (liftSlack b (fastR b p))

lemma pack_reflect (b : ℤ) (p : Table) : pack b (reflect p) = fastR b p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [reflect,pack_add,pack_slack,ih,pack,pack,fastR]

def quick (p : Table) :=
  let q := shrink p
  let b := 2*budgetR q+1
  unpack b (widthR q) (fastR b q)

lemma quick_val (p : Table) (x y : ℝ) :
    val x y (quick p) = val x (1-x-y) p := by
  unfold quick
  simp only [← pack_reflect]
  rw [unpack_correct _ _ _ _ (widthR_bound _),reflect_val,shrink_val]
  have := budgetR_bound (shrink p)
  omega

end Grid
namespace Bi

def reflectY (p : Bi) : Bi := ⟨Grid.quick p.num,p.pred⟩

lemma reflectY_val (p : Bi) (x y : ℝ) : p.reflectY.ev x y=p.turn.ev x y := by
  rw [eval_turn];unfold reflectY ev den;rw [Grid.quick_val]

end Bi

end
end MaynardTaoAnalytic.Quartic

