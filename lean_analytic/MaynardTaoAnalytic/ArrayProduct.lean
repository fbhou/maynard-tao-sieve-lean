module

public import MaynardTaoAnalytic.ArrayShift
public import MaynardTaoAnalytic.SignedDigits

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Products by integer convolution of rows. The evaluation
agrees with the original array product for all real arguments. -/
open Certificate
namespace Grid

def width : Table → ℕ
  | [] => 0
  | a::p => max a.length (width p)

def pack (b : ℤ) : Table → Z.Poly
  | [] => []
  | a::p => encode b a :: pack b p

def unpack (b : ℤ) (n : ℕ) : Z.Poly → Table
  | [] => []
  | a::p => decode b n a :: unpack b n p

def radix (p q : Table) := 2*(size p*size q)+1
def times (p q : Table) : Table :=
  let b := radix p q
  unpack b (width p+width q) (Z.times (pack b p) (pack b q))

lemma size_nn (p : Table) : 0 ≤ size p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => rw [size];exact add_nonneg (sizeRow_nn _) ih

lemma width_add (p q : Table) : width (add p q) = max (width p) (width q) := by
  induction p generalizing q with
  | nil => simp [width,add]
  | cons a p ih =>
    cases q with
    | nil => simp [width,add]
    | cons c q => rw [add,width,width,width,len_add,ih];omega

lemma width_timesX (a : Z.Poly) (q : Table) :
    width (timesX a q) ≤ a.length + width q := by
  induction q with
  | nil => simp [timesX,width]
  | cons c q ih =>
    rw [timesX,width,width]
    have := len_mul a c;omega

lemma width_mul (p q : Table) : width (mul p q) ≤ width p+width q := by
  induction p with
  | nil => simp [mul,width]
  | cons a p ih =>
    rw [mul,width_add,width,width]
    have := width_timesX a q
    simp only [List.length_nil];omega

lemma size_add (p q : Table) : size (add p q) ≤ size p+size q := by
  induction p generalizing q with
  | nil => simp [size,add]
  | cons a p ih =>
    cases q with
    | nil => simp [size,add]
    | cons c q => rw [add,size,size,size];linarith only [sizeRow_add a c,ih q]

lemma size_scale (a : ℤ) (q : Table) : size (scale a q) = |a| *size q := by
  induction q with
  | nil => simp [size,scale]
  | cons c q ih => rw [scale,size,size,sizeRow_scale,ih,mul_add]

lemma size_timesX (a : Z.Poly) (q : Table) :
    size (timesX a q) ≤ sizeRow a * size q := by
  induction q with
  | nil => simp [size,timesX]
  | cons c q ih =>
    rw [timesX,size,size,mul_add];exact add_le_add (sizeRow_mul _ _) ih

lemma size_mul (p q : Table) : size (mul p q) ≤ size p * size q := by
  induction p with
  | nil => simp [size,mul]
  | cons a p ih =>
    rw [mul]
    refine (size_add _ _).trans ?_
    rw [size,size,sizeRow,zero_add,add_mul]
    exact add_le_add (size_timesX _ _) ih

variable (b : ℤ)
lemma pack_add (p q : Table) : pack b (add p q) = Z.add (pack b p) (pack b q) := by
  induction p generalizing q with
  | nil => simp [pack,add,Z.add]
  | cons a p ih =>
    cases q with
    | nil => simp [add,pack,Z.add]
    | cons c q => rw [add,pack,pack,pack,Z.add,encode_add,ih]

lemma pack_timesX (a : Z.Poly) (q : Table) :
    pack b (timesX a q) = Z.scale (encode b a) (pack b q) := by
  induction q with
  | nil => rfl
  | cons c q ih => rw [timesX,pack,pack,Z.scale,encode_mul,ih]

lemma pack_mul (p q : Table) :
    pack b (mul p q) = Z.times (pack b p) (pack b q) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [mul,pack_add,pack_timesX,pack,pack,encode,ih,Z.times]

lemma unpack_correct (x y : ℝ) {n : ℕ} {p : Table}
    (h : 2*size p < b) (h' : width p ≤ n) :
    val x y (unpack b n (pack b p)) = val x y p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [size] at h;rw [width] at h'
    have ha := sizeRow_nn a
    have := size_nn p
    rw [pack,unpack,val,decode_correct _ (by omega) (by omega),ih (by omega) (by omega),val]

theorem times_val (p q : Table) (x y : ℝ) : val x y (times p q) = val x y p * val x y q := by
  change val x y (unpack _ _ (Z.times _ _)) = _
  rw [← pack_mul,unpack_correct _ _ _ _ (width_mul _ _),mul_val]
  unfold radix
  have := size_mul p q
  omega

end Grid

end
end MaynardTaoAnalytic.Quartic

