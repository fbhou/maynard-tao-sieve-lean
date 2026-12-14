module

public import MaynardTaoAnalytic.ChannelDiagonal

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A bivariate rational polynomial calculus. All coefficients are
integers with one common denominator. Products use the exact convolution
of the rows in ArrayProduct. -/
open Certificate

structure Bi where
  num : Grid.Table
  pred : ℕ

namespace Bi

def den (p : Bi) := p.pred+1
def ev (p : Bi) (x y : ℝ) := Grid.val x y p.num / p.den
def mkD (p : Grid.Table) (d : ℕ) : Bi := ⟨p,d-1⟩
def row (p : RP) : Bi := ⟨[p.num],p.pred⟩
def swap (p : Bi) : Bi := ⟨Grid.swap p.num,p.pred⟩
def turn (p : Bi) : Bi := ⟨Grid.reflect p.num,p.pred⟩
def strip (p : Bi) : Bi := ⟨Grid.slack p.num,p.pred⟩
def atZero (p : Bi) : RP := ⟨p.num.headD [],p.pred⟩
def X := row RP.X
def Y := X.swap
def neg (p : Bi) : Bi := ⟨Grid.scale (-1) p.num,p.pred⟩
def plus (p q : Bi) : Bi :=
  if p.pred=q.pred then ⟨Grid.add p.num q.num,p.pred⟩ else
  mkD (Grid.add (Grid.scale q.den p.num) (Grid.scale p.den q.num)) (p.den*q.den)
def product (p q : Bi) := mkD (Grid.times p.num q.num) (p.den*q.den)
def vert (p : Bi) (a : RP) := mkD (Grid.timesX a.num p.num) (p.den*a.den)
def sep (p q : RP) := mkD (Grid.sep p.num q.num) (p.den*q.den)
def zero (p : Bi) := Grid.zero p.num

instance (n : ℕ) : OfNat Bi n := ⟨row (OfNat.ofNat n)⟩
instance : Neg Bi := ⟨neg⟩
instance : Add Bi := ⟨plus⟩
instance : Sub Bi := ⟨fun p q => plus p (-q)⟩
instance : Mul Bi := ⟨product⟩

lemma den_pos (p : Bi) : 0 < p.den := Nat.succ_pos _
lemma reg (p : Bi) : R2 p.ev :=
  R2.cont (f:=p.ev) ((Grid.continuous_val _).div_const _)

variable (x y : ℝ)
lemma eval_mk (p : Grid.Table) {d : ℕ} (hd : 0 < d) :
    (mkD p d).ev x y = Grid.val x y p / d := by
  simp only [mkD,ev,den,Nat.sub_add_cancel hd]

@[simp] lemma eval_row (p : RP) : (row p).ev x y = p.ev x := by
  simp [row,ev,Grid.val,RP.ev,den,RP.den]

@[simp] lemma eval_nat (n : ℕ) : (OfNat.ofNat n : Bi).ev x y = n := by
  change (row (OfNat.ofNat n)).ev x y = _
  rw [eval_row,RP.ev_nat]

@[simp] lemma eval_swap (p : Bi) : p.swap.ev x y = p.ev y x := by
  simp only [swap,ev,Grid.val_swap,den]

@[simp] lemma eval_turn (p : Bi) : p.turn.ev x y = p.ev x (1-x-y) := by
  simp only [turn,ev,Grid.reflect_val,den]

@[simp] lemma eval_strip (p : Bi) : p.strip.ev x y = (1-x-y)*p.ev x y := by
  simp only [strip,ev,Grid.slack_val,den,mul_div_assoc]

@[simp] lemma eval_atZero (p : Bi) : p.atZero.ev x = p.ev x 0 := by
  unfold atZero ev RP.ev RP.den den
  cases p.num <;> simp [Grid.val,Certificate.Z.val]

@[simp] lemma eval_X : X.ev x y = x := by rw [X,eval_row,RP.ev_X]
@[simp] lemma eval_Y : Y.ev x y = y := by rw [Y,eval_swap,eval_X]

@[simp] lemma eval_add (p q : Bi) : (p+q).ev x y = p.ev x y+q.ev x y := by
  change (plus p q).ev x y = _
  unfold plus
  split
  · rename_i h
    simp only [Grid.val_add,ev,den,h,add_div]
  have hp := p.den_pos
  have hq := q.den_pos
  rw [eval_mk x y _ (Nat.mul_pos hp hq),Grid.val_add,Grid.val_scale,Grid.val_scale,ev,ev]
  push_cast;field_simp

@[simp] lemma eval_neg (p : Bi) : (-p).ev x y = -p.ev x y := by
  change (neg p).ev x y = _
  simp [neg,ev,Grid.val_scale,den,neg_div]

@[simp] lemma eval_sub (p q : Bi) : (p-q).ev x y = p.ev x y-q.ev x y := by
  change (p+ -q).ev x y = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] lemma eval_mul (p q : Bi) : (p*q).ev x y = p.ev x y*q.ev x y := by
  change (product p q).ev x y = _
  rw [product,eval_mk x y _ (Nat.mul_pos p.den_pos q.den_pos),Grid.times_val,
    Nat.cast_mul,ev,ev,div_mul_div_comm]

@[simp] lemma eval_vert (p : Bi) (q : RP) : (p.vert q).ev x y = q.ev x*p.ev x y := by
  rw [vert,eval_mk x y _ (Nat.mul_pos p.den_pos q.den_pos),Grid.timesX_val,Nat.cast_mul,
    RP.ev,ev,div_mul_div_comm,mul_comm (p.den:ℝ)]

@[simp] lemma eval_sep (p q : RP) : (sep p q).ev x y = p.ev x*q.ev y := by
  rw [sep,eval_mk x y _ (Nat.mul_pos p.den_pos q.den_pos),Grid.sep_val,
    Nat.cast_mul,RP.ev,RP.ev,div_mul_div_comm]

theorem equal {p q : Bi} (h : (p-q).zero = true) : p.ev x y = q.ev x y := by
  rw [← sub_eq_zero,← eval_sub,ev,Grid.val_zero x y h,zero_div]

end Bi

end
end MaynardTaoAnalytic.Quartic

