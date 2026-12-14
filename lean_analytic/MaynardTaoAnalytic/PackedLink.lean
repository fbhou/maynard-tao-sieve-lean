module

public import MaynardTaoAnalytic.PackedSlack

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A signed row computation of the two nested Horner sums. -/
open Grid Certificate
namespace Interaction

def rowLimit (i j : ℕ) (a : Z.Poly) : Table → ℤ
  | [] => 0
  | c::q =>
    let r := sizeRow a * sizeRow c
    |dTerm i j| * r + 3*(|cTerm i j| * r + rowLimit i (j+1) a q)
def limit (q : Table) (i : ℕ) : Table → ℤ
  | [] => 0
  | a::p => rowLimit i 0 a q + 3*limit q (i+1) p

lemma linkRow_limit (i j : ℕ) (a : Z.Poly) (q : Table) :
    size (linkRow i j a q) ≤ rowLimit i j a q := by
  induction q generalizing j with
  | nil => exact le_rfl
  | cons c q ih =>
    rw [linkRow,rowLimit]
    refine (size_add _ _).trans (add_le_add ?_ ((size_slack _).trans ?_))
    · rw [size_scale,size_sep]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 3)
    refine (size_add _ _).trans (add_le_add ?_ (ih _))
    rw [size_scale,size_sep]

lemma links_limit (q : Table) (i : ℕ) (p : Table) :
    size (links q i p) ≤ limit q i p := by
  induction p generalizing i with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [links,limit]
    exact (size_add _ _).trans (add_le_add (linkRow_limit _ _ _ _)
      ((size_slack _).trans (mul_le_mul_of_nonneg_left (ih _) (by decide))))

variable (b : ℤ)

def packedRow (i j : ℕ) (a : ℤ) : Table → Z.Poly
  | [] => []
  | c::q =>
    let h := Z.scale a c
    Z.add (Z.scale (dTerm i j) h)
      (liftSlack b (Z.add (Z.scale (cTerm i j) h) (packedRow i (j+1) a q)))

def packedLinks (q : Table) (i : ℕ) : Table → Z.Poly
  | [] => []
  | a::p => Z.add (packedRow b i 0 (encode b a) q) (liftSlack b (packedLinks q (i+1) p))

lemma packedRow_val (i j : ℕ) (a : Z.Poly) (q : Table) :
    pack b (linkRow i j a q)=packedRow b i j (encode b a) q := by
  induction q generalizing j with
  | nil => rfl
  | cons c q ih =>
    simp only [linkRow,packedRow,pack_add,pack_scale,pack_slack,pack_sep,ih]

lemma packedLinks_val (q : Table) (i : ℕ) (p : Table) :
    pack b (links q i p)=packedLinks b q i p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => rw [links,pack_add,pack_slack,packedRow_val,ih,packedLinks]

def verified (q : Bi) :=
  decide (2*((q.den:ℤ) * limit coarse 0 coarse + (bilinear.den:ℤ)*size q.num)<b) &&
    Z.zero (Z.add (Z.scale q.den (packedLinks b coarse 0 coarse))
      (Z.scale (-(bilinear.den:ℤ)) (pack b q.num)))

theorem verified_eq {q : Bi} (h : verified b q = true) (x y : ℝ) :
    bilinear.ev x y=q.ev x y := by
  rw [verified,Bool.and_eq_true,decide_eq_true_eq] at h
  let r := add (Grid.scale q.den (links coarse 0 coarse)) (Grid.scale (-(bilinear.den:ℤ)) q.num)
  have hz : Z.zero (pack b r)=true := by
    unfold r;rw [pack_add,pack_scale,pack_scale,packedLinks_val];exact h.2
  have hs : 2*size r < b := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((size_add _ _).trans ?_) (by decide)) h.1
    rw [size_scale,size_scale,abs_neg,Nat.abs_cast,Nat.abs_cast]
    exact add_le_add (mul_le_mul_of_nonneg_left (links_limit _ _ _) (by positivity)) le_rfl
  have he := val_zero x y (zero_at_pack hs hz)
  unfold r at he
  rw [val_add,val_scale,val_scale] at he
  push_cast at he
  rw [Bi.ev,Bi.ev,div_eq_div_iff (by have := bilinear.den_pos;positivity)
    (by have := q.den_pos;positivity)]
  change val x y (links coarse 0 coarse)*q.den = _
  linarith only [he]

end Interaction

end
end MaynardTaoAnalytic.Quartic

