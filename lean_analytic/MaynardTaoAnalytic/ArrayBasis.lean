module

public import MaynardTaoAnalytic.RationalPolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Finite integer arrays. The outer power is that of y. We use
the same array for the power and cosine bases. -/
open Certificate

namespace Grid

abbrev Table := List Z.Poly

def row (u : ℕ → ℝ) (i : ℕ) : Z.Poly → ℝ
  | [] => 0
  | a::p => u i*a + row u (i+1) p

def read (u v : ℕ → ℝ) (i : ℕ) : Table → ℝ
  | [] => 0
  | a::p => v i*row u 0 a + read u v (i+1) p

def val (x y : ℝ) : Table → ℝ
  | [] => 0
  | a::p => Z.val x a+y*val x y p

def add : Table → Table → Table
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => Z.add a b::add p q

def scale (c : ℤ) : Table → Table
  | [] => []
  | a::p => Z.scale c a::scale c p

def place : Z.Poly → Table → Table
  | [],p => p.map (0 :: ·)
  | a::v,[] => [a]::place v []
  | a::v,b::p => (a::b)::place v p

def swap : Table → Table
  | [] => []
  | a::p => place a (swap p)

def zero : Table → Bool
  | [] => true
  | a::p => Z.zero a && zero p

lemma row_pow (x : ℝ) (i : ℕ) (p : Z.Poly) :
    row (x ^ ·) i p = x^i*Z.val x p := by
  induction p generalizing i with
  | nil => simp [row,Z.val]
  | cons a p ih =>
    rw [row,ih,Z.val,pow_succ]
    ring

lemma read_pow (x y : ℝ) (i : ℕ) (p : Table) :
    read (x ^ ·) (y ^ ·) i p = y^i*val x y p := by
  induction p generalizing i with
  | nil => simp [read,val]
  | cons a p ih =>
    rw [read,row_pow,ih,val,pow_succ,pow_zero]
    ring

variable (u v : ℕ → ℝ) (i : ℕ)
lemma row_add (p q : Z.Poly) :
    row u i (Z.add p q) = row u i p+row u i q := by
  induction p generalizing i q with
  | nil => simp [row,Z.add]
  | cons a p ih =>
    cases q with
    | nil => simp [row,Z.add]
    | cons b q => rw [Z.add,row,row,row,ih,Int.cast_add];ring

lemma row_scale (c : ℤ) (p : Z.Poly) :
    row u i (Z.scale c p) = c*row u i p := by
  induction p generalizing i with
  | nil => simp [row,Z.scale]
  | cons a p ih => rw [Z.scale,row,row,Int.cast_mul,ih];ring

lemma read_add (p q : Table) :
    read u v i (add p q) = read u v i p+read u v i q := by
  induction p generalizing i q with
  | nil => simp [read,add]
  | cons a p ih =>
    cases q with
    | nil => simp [read,add]
    | cons b q => rw [add,read,read,read,ih,row_add];ring

lemma read_scale (c : ℤ) (p : Table) :
    read u v i (scale c p) = c*read u v i p := by
  induction p generalizing i with
  | nil => simp [read,scale]
  | cons a p ih => rw [scale,read,read,row_scale,ih];ring

lemma row_shift (p : Z.Poly) : row u (i+1) p = row (fun j => u (j+1)) i p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => rw [row,row,ih]

lemma read_shift (p : Table) : read u v (i+1) p = read u (fun j => v (j+1)) i p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => rw [read,read,ih]

lemma read_place (a : Z.Poly) (p : Table) :
    read u v i (place a p) = u 0*row v i a + read (fun j => u (j+1)) v i p := by
  induction a generalizing i p with
  | nil =>
    induction p generalizing i with
    | nil => simp [place,read,row]
    | cons a p ih =>
      simp only [place,List.map_cons,row,read,Int.cast_zero,mul_zero,zero_add] at *
      rw [row_shift,ih]
  | cons a w ih =>
    cases p with
    | nil =>
      rw [place,read,read,ih];simp only [row,read];ring
    | cons b p =>
      rw [place,read,row,row,ih,read,row_shift];ring

lemma read_swap (p : Table) :
    read u v 0 (swap p) = read v u 0 p := by
  induction p generalizing u with
  | nil => rfl
  | cons a p ih => rw [swap,read_place,ih,read,read_shift]

variable (x y : ℝ)
lemma ordinary (p : Table) : read (x ^ ·) (y ^ ·) 0 p = val x y p := by
  rw [read_pow,pow_zero,one_mul]

lemma val_add (p q : Table) :
    val x y (add p q) = val x y p+val x y q := by
  rw [← ordinary,read_add,ordinary,ordinary]

lemma val_scale (c : ℤ) (p : Table) :
    val x y (scale c p) = c*val x y p := by
  rw [← ordinary,read_scale,ordinary]

lemma val_swap (p : Table) : val x y (swap p) = val y x p := by
  rw [← ordinary,read_swap,ordinary]

lemma val_zero {p : Table} (h : zero p = true) : val x y p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [zero,Bool.and_eq_true] at h
    rw [val,Z.val_zero x h.1,ih h.2];ring

lemma continuous_val (p : Table) : Continuous (fun t : ℝ × ℝ => val t.1 t.2 p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    simp only [val]
    exact ((Z.continuous_val _).comp continuous_fst).add (continuous_snd.mul ih)

end Grid

end
end MaynardTaoAnalytic.Quartic

