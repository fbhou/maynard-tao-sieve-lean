module

public import MaynardTaoAnalytic.ArrayBasis

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Unit-square and simplex coordinate changes. The coefficient
formulas use no polynomial division. -/
open Certificate
namespace Grid

def shiftX : Table → Table
  | [] => []
  | a::p => (0::a)::shiftX p

def shear (p : Table) := add p (scale (-1) (shiftX p))
def slack (p : Table) := add (shear p) (scale (-1) ([]::p))

def reflect : Table → Table
  | [] => []
  | a::p => add [a] (slack (reflect p))

def unit : Table → Table
  | [] => []
  | a::p => a::shear (unit p)

def prime (i : ℕ) : Table → Table
  | [] => []
  | a::p => Z.scale i a::prime (i+1) p
def derivY : Table → Table
  | [] => []
  | _::p => prime 1 p

variable (x y : ℝ)

lemma shiftX_val (p : Table) : val x y (shiftX p) = x*val x y p := by
  induction p with
  | nil => simp [val,shiftX]
  | cons a p ih => rw [shiftX,val,val,Z.val,ih,Int.cast_zero];ring

lemma shear_val (p : Table) : val x y (shear p) = (1-x)*val x y p := by
  rw [shear,val_add,val_scale,shiftX_val]
  push_cast;ring

lemma slack_val (p : Table) : val x y (slack p) = (1-x-y)*val x y p := by
  rw [slack,val_add,shear_val,val_scale,val,Z.val]
  push_cast;ring

lemma reflect_val (p : Table) : val x y (reflect p) = val x (1-x-y) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [reflect,val_add,slack_val,ih,val,val,val];ring

lemma unit_val (p : Table) : val x y (unit p) = val x ((1-x)*y) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [unit,val,shear_val,ih,val];ring

lemma prime_val (i : ℕ) (p : Table) :
    val x y (prime i p) = i*val x y p+y*val x y (derivY p) := by
  cases p with
  | nil => simp [val,prime,derivY]
  | cons a p =>
    rw [prime,val,val,derivY,Z.val_scale]
    have he (n j : ℕ) (r : Table) : val x y (prime (n+j) r) =
        n*val x y r + val x y (prime j r) := by
      induction r generalizing j with
      | nil => simp [prime,val]
      | cons c r hr =>
        rw [prime,prime,val,val,val,Z.val_scale,Z.val_scale,Nat.add_assoc,hr];push_cast;ring
    rw [he i 1];push_cast;ring

lemma hasDerivY (p : Table) :
    HasDerivAt (fun z => val x z p) (val x y (derivY p)) y := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    rw [show derivY (a::p) = prime 1 p by rfl,prime_val]
    have h := (hasDerivAt_const y (Z.val x a)).add ((hasDerivAt_id' y).mul ih)
    simp only [Nat.cast_one,one_mul,zero_add] at h ⊢
    exact h

def timesX (p : Z.Poly) : Table → Table
  | [] => []
  | a::q => Z.times p a::timesX p q

lemma timesX_val (p : Z.Poly) (q : Table) :
    val x y (timesX p q) = Z.val x p*val x y q := by
  induction q with
  | nil => simp [val,timesX]
  | cons a q ih => rw [timesX,val,val,Z.val_times,ih];ring

def mul : Table → Table → Table
  | [],_ => []
  | a::p,q => add (timesX a q) ([]::mul p q)

lemma mul_val (p q : Table) : val x y (mul p q) = val x y p*val x y q := by
  induction p with
  | nil => simp [val,mul]
  | cons a p ih =>
    rw [mul,val_add,timesX_val,val,val,Z.val,ih];ring

end Grid

end
end MaynardTaoAnalytic.Quartic

