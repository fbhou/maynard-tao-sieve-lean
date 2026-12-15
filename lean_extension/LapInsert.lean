module

public import LapMass

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Algebra for the edge between neighboring sectors. With x in
the extra position, the slack in the other argument is s+x. -/
variable {n : ℕ} {a z : ℝ} {i j : Key}

def append (X : Vec n) (x : ℝ) : Vec (n+1) := (Fin.last _).insertNth x X

@[fun_prop] lemma append_meas : Measurable (fun p : Vec n × ℝ => append p.1 p.2) :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.measurable.comp measurable_swap

lemma base_append (a : ℝ) (X : Vec n) (x : ℝ) :
    √(↑(n+1:ℕ):ℝ)*base a (append X x) = cell a x*base a X := by
  have hn : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  rw [base,base,append,Fin.prod_univ_succAbove _ (Fin.last n),Nat.factorial_succ,
    Nat.cast_mul,Real.sqrt_mul hn.le]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  field_simp

lemma feat_append (r : ℕ) (X : Vec n) (x : ℝ) :
    feature r (append X x) = x^r+feature r X := feature_at _ _ _ _

lemma binstep (hi : i.2 ≤ 1) (X : Vec n) (x : ℝ) :
    feature 2 (append X x)^i.2*feature 2 X^j.2 =
    feature 2 X^(i.2+j.2)+(i.2:ℝ)*x^2*feature 2 X^j.2 := by
  rw [feat_append]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h|h
  · simp [h]
  rw [h,pow_add]
  simp only [pow_one,Nat.cast_one];ring

def kernel (a z : ℝ) (i j : Key) (s : ℝ) (X : Vec n) (x : ℝ) :=
  (fall z s*positivePower i.1 s)*(x+s)^j.1 *
    (vol a z (i.2+j.2) X*(atom a z x*x)+
      (i.2:ℝ)*vol a z j.2 X*(atom a z x*x^3))

def edge (a : ℝ) (i j : Key) (R : ℝ) (X : Vec n) (x : ℝ) :=
  (√(↑(n+1:ℕ):ℝ)*mono a i R (append X x))*mono a j R X

lemma edge_shift (ha : 0 < a) (hi : i.2 ≤ 1) (z : ℝ) (j : Key)
    (s : ℝ) (X : Vec n) (x : ℝ) :
    fall z (s+(x+feature 1 X))*edge a i j (s+(x+feature 1 X)) X x =
    kernel a z i j s X x := by
  rw [edge,mono,mono,feat_append,pow_one,add_sub_cancel_right,
    show s+(x+feature 1 X)-feature 1 X=x+s by ring,
    ←mul_assoc (√(↑(n+1:ℕ):ℝ)),←mul_assoc (√(↑(n+1:ℕ):ℝ)),base_append]
  rcases le_or_gt x a with hx|hx
  · simp [cell_off hx,kernel,atom_off z hx]
  rcases le_or_gt s 0 with hs|hs
  · simp [power_off hs,kernel]
  have ht := add_pos (ha.trans hx) hs
  rw [power_at ht,fall_add,fall_add,kernel,vol,vol,←density_id]
  have he := binstep (j:=j) hi X x
  have h₁ : atom a z x*x = fall z x*cell a x := by rw [atom,mul_assoc,cell_id ha]
  rw [show atom a z x*x^3 = (atom a z x*x)*x^2 by ring,h₁]
  linear_combination (fall z s*fall z x*fall z (feature 1 X)*cell a x*base a X^2*
    positivePower i.1 s*(x+s)^j.1) * he

end
end XorOpenProblems.Laplace
