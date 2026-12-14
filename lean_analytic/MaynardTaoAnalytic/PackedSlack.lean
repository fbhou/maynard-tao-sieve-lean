module

public import MaynardTaoAnalytic.InteractionArrays

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Compute the bilinear identity a row at a time, without forming
its intermediate two-variable arrays. The size bound rules out any
carry in the signed representation. -/
open Certificate
namespace Grid

lemma zero_at_code {b : ℤ} {p : Z.Poly}
    (hs : 2*sizeRow p < b) (hz : encode b p = 0) : Z.zero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [sizeRow] at hs
    rw [encode] at hz
    have hp := sizeRow_nn p
    have ha := abs_nonneg a
    have hd := digit_step b (a:=a) (by omega) (encode b p)
    have he := digit_step b (a:=0) (by rw [abs_zero];omega) 0
    rw [hz] at hd
    rw [mul_zero,zero_add] at he
    have h₀ := hd.1.symm.trans he.1
    have h₁ := hd.2.symm.trans he.2
    rw [Z.zero,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h₀,ih (by omega) h₁⟩

lemma zero_at_pack {b : ℤ} {p : Table}
    (hs : 2*size p < b) (hz : Z.zero (pack b p) = true) : zero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [size] at hs
    rw [pack,Z.zero,Bool.and_eq_true,decide_eq_true_eq] at hz
    have h₀ := sizeRow_nn a
    have h₁ := size_nn p
    rw [zero,Bool.and_eq_true]
    exact ⟨zero_at_code (by omega) hz.1,ih (by omega) hz.2⟩

lemma size_shift (p : Table) : size (shiftX p)=size p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [shiftX,size,size,sizeRow,abs_zero,zero_add,ih]

lemma size_slack (p : Table) : size (slack p) ≤ 3*size p := by
  have ha := size_add p (Grid.scale (-1) (shiftX p))
  have hb := size_add (shear p) (Grid.scale (-1) ([]::p))
  rw [size_scale,size_shift] at ha
  rw [size_scale,size,sizeRow] at hb
  unfold slack shear at *
  norm_num at ha hb
  linarith only [ha,hb]

lemma size_sep (a c : Z.Poly) : size (sep a c) = sizeRow a*sizeRow c := by
  induction c with
  | nil => simp [sep,size,sizeRow]
  | cons b c ih => rw [sep,size,sizeRow,sizeRow_scale,ih];ring

variable (b : ℤ)

lemma pack_scale (c : ℤ) (p : Table) :
    pack b (Grid.scale c p) = Z.scale c (pack b p) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [Grid.scale,pack,pack,Z.scale,encode_scale,ih]

lemma pack_sep (a c : Z.Poly) : pack b (sep a c)=Z.scale (encode b a) c := by
  induction c with
  | nil => rfl
  | cons d c ih => rw [sep,pack,encode_scale,Z.scale,ih,mul_comm]

lemma pack_shift (p : Table) : pack b (shiftX p) = Z.scale b (pack b p) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [shiftX,pack,encode,zero_add,ih,pack,Z.scale]

def liftSlack (v : Z.Poly) :=
  Z.add (Z.add v (Z.scale (-1) (Z.scale b v))) (Z.scale (-1) (0::v))

theorem pack_slack (p : Table) : pack b (slack p) = liftSlack b (pack b p) := by
  rw [slack,pack_add,shear,pack_add,pack_scale,pack_shift,pack_scale,pack,encode]
  rfl

end Grid

end
end MaynardTaoAnalytic.Quartic

