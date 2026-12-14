module

public import MaynardTaoAnalytic.IntegerPolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Rational polynomials with a single common denominator. The stored
denominator is one less than its value, so every representation is valid. -/
structure RP where
  num : Z.Poly
  pred : ℕ

namespace RP
def den (p : RP) := p.pred+1
def ev (p : RP) (x : ℝ) := Z.val x p.num / p.den
def make (c : Z.Poly) (n : ℕ) : RP := ⟨c,n-1⟩
def integer (a : ℤ) : RP := ⟨[a],0⟩
def frac (a : ℤ) (b : ℕ) : RP := make [a] b
def X : RP := ⟨[0,1],0⟩

instance (n : ℕ) : OfNat RP n := ⟨integer n⟩
instance : Add RP := ⟨fun p q => if p.pred = q.pred then ⟨Z.add p.num q.num,p.pred⟩ else
    make (Z.add (Z.scale q.den p.num) (Z.scale p.den q.num)) (p.den*q.den)⟩
instance : Neg RP := ⟨fun p => ⟨Z.scale (-1) p.num,p.pred⟩⟩
instance : Sub RP := ⟨fun p q => p + -q⟩
instance : Mul RP := ⟨fun p q => make (Z.times p.num q.num) (p.den*q.den)⟩

def divide (p : RP) (n : ℕ) : RP := make p.num (p.den*n)
def pow (p : RP) : ℕ → RP
  | 0 => 1
  | k+1 => pow p k * p
instance : Pow RP ℕ := ⟨pow⟩

lemma den_pos (p : RP) : 0 < p.den := Nat.succ_pos _

lemma make_val (c : Z.Poly) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (make c n).ev x = Z.val x c/n := by
  simp only [make,ev,den,Nat.sub_add_cancel hn]

@[simp] lemma ev_int (a : ℤ) (x : ℝ) : (integer a).ev x = a := by simp [integer,ev,Z.val,den]
@[simp] lemma ev_nat (n : ℕ) (x : ℝ) : (OfNat.ofNat n : RP).ev x = n := by
  change (integer n).ev x = _;simp
@[simp] lemma ev_one (x : ℝ) : (1:RP).ev x = 1 := by simpa using ev_nat 1 x
@[simp] lemma ev_zero (x : ℝ) : (0:RP).ev x = 0 := by simpa using ev_nat 0 x
@[simp] lemma ev_frac (a : ℤ) {n : ℕ} (hn : 0 < n) (x : ℝ) : (frac a n).ev x = a/n := by
  rw [frac,make_val _ hn];simp [Z.val]
@[simp] lemma ev_X (x : ℝ) : X.ev x = x := by simp [X,ev,Z.val,den]

@[simp] lemma ev_add (p q : RP) (x : ℝ) : (p+q).ev x = p.ev x + q.ev x := by
  change (if p.pred = q.pred then (⟨Z.add p.num q.num,p.pred⟩ : RP) else
    make (Z.add (Z.scale q.den p.num) (Z.scale p.den q.num)) (p.den*q.den)).ev x = _
  split
  · rename_i he
    simp only [ev,den,Z.val_add,he,add_div]
  have hp := den_pos p
  have hq := den_pos q
  rw [make_val _ (Nat.mul_pos hp hq),Z.val_add,Z.val_scale,Z.val_scale]
  unfold ev;push_cast;field_simp

@[simp] lemma ev_neg (p : RP) (x : ℝ) : (-p).ev x = -p.ev x := by
  change Z.val x (Z.scale (-1) p.num)/p.den = _
  rw [Z.val_scale];simp [ev,neg_div]

@[simp] lemma ev_sub (p q : RP) (x : ℝ) : (p-q).ev x = p.ev x-q.ev x := by
  change (p + -q).ev x = _;rw [ev_add,ev_neg,sub_eq_add_neg]

@[simp] lemma ev_mul (p q : RP) (x : ℝ) : (p*q).ev x = p.ev x*q.ev x := by
  change (make (Z.times p.num q.num) (p.den*q.den)).ev x = _
  rw [make_val _ (Nat.mul_pos p.den_pos q.den_pos),Z.val_times,Nat.cast_mul,ev,ev,
    div_mul_div_comm]

@[simp] lemma ev_divide (p : RP) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (p.divide n).ev x = p.ev x/n := by
  rw [divide,make_val _ (Nat.mul_pos p.den_pos hn),Nat.cast_mul,ev,div_div]

@[simp] lemma ev_pow (p : RP) (n : ℕ) (x : ℝ) : (p^n).ev x = p.ev x^n := by
  change (pow p n).ev x = _
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow,ev_mul,ih,pow_succ]

lemma cont (p : RP) : Continuous p.ev := (Z.continuous_val _).div_const _
lemma diff (p : RP) : Differentiable ℝ p.ev := (Z.differentiable_val _).div_const _

def nonneg (p : RP) (k : ℕ) := Z.check k p.num
def zero (p : RP) := Z.zero p.num

theorem eval_nonneg {p : RP} {k : ℕ} (h : p.nonneg k = true)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ p.ev x :=
  div_nonneg (Z.certified h x hx) (Nat.cast_nonneg _)

theorem eval_zero {p : RP} (h : p.zero = true) (x : ℝ) : p.ev x = 0 := by
  rw [ev,Z.val_zero x h,zero_div]

lemma equal {p q : RP} (h : (p-q).zero = true) (x : ℝ) : p.ev x = q.ev x := by
  have hh := eval_zero h x;rw [ev_sub] at hh;exact sub_eq_zero.mp hh

lemma le {p q : RP} {k : ℕ} (h : (q-p).nonneg k = true)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : p.ev x ≤ q.ev x := by
  have hh := eval_nonneg h hx;rw [ev_sub] at hh;exact sub_nonneg.mp hh

end RP

end
end MaynardTaoAnalytic.Certificate

