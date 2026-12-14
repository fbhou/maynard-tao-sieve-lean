module

public import MaynardTaoAnalytic.CosineBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact signed radix arithmetic for univariate integer polynomials.
The radix exceeds twice the sum of absolute coefficients. -/
open Certificate
namespace Grid

def encode (b : ℤ) : Z.Poly → ℤ
  | [] => 0
  | a::p => a+b*encode b p

def digit (b z : ℤ) := (z + b/2) % b - b/2
def decode (b : ℤ) : ℕ → ℤ → Z.Poly
  | 0,_ => []
  | n+1,z => digit b z :: decode b n ((z+b/2)/b)

variable (b : ℤ)
lemma encode_add (p q : Z.Poly) :
    encode b (Z.add p q) = encode b p+encode b q := by
  induction p generalizing q with
  | nil => simp [Z.add,encode]
  | cons a p ih =>
    cases q with
    | nil => simp [Z.add,encode]
    | cons c q => rw [Z.add,encode,encode,encode,ih];ring

lemma encode_scale (a : ℤ) (p : Z.Poly) :
    encode b (Z.scale a p) = a*encode b p := by
  induction p with
  | nil => simp [Z.scale,encode]
  | cons c p ih => rw [Z.scale,encode,encode,ih];ring

lemma encode_mul (p q : Z.Poly) :
    encode b (Z.times p q) = encode b p*encode b q := by
  induction p with
  | nil => simp [Z.times,encode]
  | cons a p ih => rw [Z.times,encode_add,encode_scale,encode,encode,ih];ring

lemma code_val (p : Z.Poly) : Z.val (b:ℝ) p = encode b p := by
  induction p with
  | nil => simp [Z.val,encode]
  | cons a p ih => rw [Z.val,encode,ih];push_cast;rfl

lemma sizeRow_nn (p : Z.Poly) : 0 ≤ sizeRow p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [sizeRow];positivity

lemma sizeRow_add (p q : Z.Poly) :
    sizeRow (Z.add p q) ≤ sizeRow p+sizeRow q := by
  induction p generalizing q with
  | nil => simp [Z.add,sizeRow]
  | cons a p ih =>
    cases q with
    | nil => simp [Z.add,sizeRow]
    | cons c q =>
      rw [Z.add,sizeRow,sizeRow,sizeRow]
      linarith only [ih q,abs_add_le a c]

lemma sizeRow_scale (a : ℤ) (p : Z.Poly) :
    sizeRow (Z.scale a p) = |a| *sizeRow p := by
  induction p with
  | nil => simp [Z.scale,sizeRow]
  | cons c p ih => rw [Z.scale,sizeRow,sizeRow,abs_mul,ih,mul_add]

lemma sizeRow_mul (p q : Z.Poly) :
    sizeRow (Z.times p q) ≤ sizeRow p * sizeRow q := by
  induction p with
  | nil => simp [Z.times,sizeRow]
  | cons a p ih =>
    rw [Z.times]
    refine (sizeRow_add _ _).trans ?_
    rw [sizeRow_scale,sizeRow,sizeRow,abs_zero,zero_add,add_mul]
    exact add_le_add le_rfl ih

lemma len_add (p q : Z.Poly) :
    (Z.add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [Z.add]
  | cons a p ih =>
    cases q with
    | nil => simp [Z.add]
    | cons c q => rw [Z.add,List.length_cons,List.length_cons,List.length_cons,ih];omega

lemma len_scale (a : ℤ) (p : Z.Poly) : (Z.scale a p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [Z.scale,List.length_cons,List.length_cons,ih]

lemma len_mul (p q : Z.Poly) : (Z.times p q).length ≤ p.length+q.length := by
  induction p with
  | nil => simp [Z.times]
  | cons a p ih =>
    rw [Z.times,len_add,len_scale,List.length_cons,List.length_cons];omega

lemma digit_step {a : ℤ} (h : 2*|a| < b) (k : ℤ) :
    digit b (a+b*k) = a ∧ (a+b*k+b/2)/b = k := by
  have hb : 0 < b := lt_of_le_of_lt (by positivity) h
  have hp : 0 ≤ a+b/2 := by have := neg_le_abs a;omega
  have hl : a+b/2 < b := by have := le_abs_self a;omega
  unfold digit
  rw [show a+b*k+b/2 = (a+b/2)+b*k by ring,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hp hl,Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt hp hl]
  omega

lemma decode_zero (hb : 0 < b) (n : ℕ) (x : ℝ) :
    Z.val x (decode b n 0) = 0 := by
  have hd := digit_step b (a:=0) (by simpa) 0
  simp only [mul_zero,zero_add] at hd
  induction n with
  | zero => rfl
  | succ n ih => rw [decode,Z.val,hd.1,zero_add,hd.2,ih];simp

theorem decode_correct {n : ℕ} {p : Z.Poly} (h : 2*sizeRow p < b)
    (h' : p.length ≤ n) (x : ℝ) :
    Z.val x (decode b n (encode b p)) = Z.val x p := by
  induction p generalizing n with
  | nil =>
    rw [encode,decode_zero, Z.val]
    simpa [sizeRow] using h
  | cons a p ih =>
    rw [sizeRow] at h
    have hs := sizeRow_nn p
    have hd := digit_step b (a:=a) (by omega) (encode b p)
    cases n with
    | zero => simp at h'
    | succ n =>
      rw [encode,decode,Z.val,hd.1,hd.2,ih (by have := abs_nonneg a;omega)
        (by simpa using h'),Z.val]

end Grid

end
end MaynardTaoAnalytic.Quartic

