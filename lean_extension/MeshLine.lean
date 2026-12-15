module

public import MeshBands
public import PriceLimit

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Piecewise linear interpolation on the nonnegative axis, extended
by the initial value on the negative half-line. -/

def mix (t x y : ℝ) := (1-t)*x+t*y
def frac (x : ℝ) := max x 0-⌊max x 0⌋₊
def idx (x : ℝ) := ⌊max x 0⌋₊
def line (f : ℕ → ℝ) (x : ℝ) := mix (frac x) (f (idx x)) (f (idx x+1))

variable {t x y u v a b c : ℝ} {i : ℕ}

lemma weights (ht : t ∈ Icc 0 1) : 0 ≤ t ∧ 0 ≤ 1-t := ⟨ht.1,sub_nonneg.mpr ht.2⟩

lemma mix_mono (ht : t ∈ Icc 0 1) (hx : x ≤ u) (hy : y ≤ v) :
    mix t x y ≤ mix t u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx (weights ht).2)
    (mul_le_mul_of_nonneg_left hy ht.1)

@[simp] lemma mix_self (t x : ℝ) : mix t x x = x := by unfold mix;ring
@[simp] lemma mix_zero (x y : ℝ) : mix 0 x y = x := by simp [mix]
@[simp] lemma mix_one (x y : ℝ) : mix 1 x y = y := by simp [mix]

lemma mix_le (ht : t ∈ Icc 0 1) (hx : x ≤ a) (hy : y ≤ a) : mix t x y ≤ a :=
  (mix_mono ht hx hy).trans_eq (mix_self _ _)

lemma le_mix (ht : t ∈ Icc 0 1) (hx : a ≤ x) (hy : a ≤ y) : a ≤ mix t x y :=
  (mix_self t a).symm.le.trans (mix_mono ht hx hy)

lemma mix_range (ht : t ∈ Icc 0 1) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    mix t x y ∈ Icc a b := ⟨le_mix ht hx.1 hy.1,mix_le ht hx.2 hy.2⟩

lemma mix_swap (t x a b c d : ℝ) :
    mix t (mix x a b) (mix x c d) = mix x (mix t a c) (mix t b d) := by
  unfold mix;ring

lemma mix_sub (t a b c d : ℝ) :
    mix t a b - mix t c d = mix t (a-c) (b-d) := by unfold mix;ring
lemma mix_add (t a b c d : ℝ) :
    mix t a b + mix t c d = mix t (a+c) (b+d) := by unfold mix;ring
lemma mix_mul (t a b c : ℝ) : c*mix t a b = mix t (c*a) (c*b) := by unfold mix;ring

lemma frac_mem (x : ℝ) : frac x ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (le_max_right x 0)),
    sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le⟩

lemma frac_eq (hx : 0 ≤ x) : (idx x:ℝ)+frac x = x := by
  unfold idx frac
  rw [add_sub_cancel,max_eq_left hx]

lemma idx_mem (hx : 0 ≤ x) : x ∈ Icc (idx x:ℝ) (idx x+1) := by
  have h := frac_mem x
  exact ⟨by linarith only [frac_eq hx,h.1],by linarith only [frac_eq hx,h.2]⟩

lemma line_off (f : ℕ → ℝ) (hx : x ≤ 0) : line f x = f 0 := by
  simp [line,frac,idx,max_eq_right hx]

@[simp] lemma line_cast (f : ℕ → ℝ) (i : ℕ) : line f i = f i := by
  simp [line,frac,idx]

lemma line_eq (f : ℕ → ℝ) (hx : x ∈ Icc (i:ℝ) (i+1)) :
    line f x = mix (x-i) (f i) (f (i+1)) := by
  rcases hx.2.eq_or_lt with he|he
  · rw [he,add_sub_cancel_left,mix_one,←Nat.cast_one (R:=ℝ),← Nat.cast_add,line_cast]
  have h₀ := (Nat.cast_nonneg i).trans hx.1
  have h : idx x = i := by rw [idx,max_eq_left h₀];exact (Nat.floor_eq_iff h₀).mpr ⟨hx.1,he⟩
  rw [line,h,show frac x=x-i by
    have hh := frac_eq h₀
    rw [h] at hh;linarith]

lemma line_plus (f : ℕ → ℝ) (i : ℕ) (ht : t ∈ Icc 0 1) :
    line f (i+t) = mix t (f i) (f (i+1)) := by
  rw [line_eq (i:=i) _ ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩,add_sub_cancel_left]

lemma line_mono {f g : ℕ → ℝ} (h : ∀ i,f i ≤ g i) (x : ℝ) : line f x ≤ line g x :=
  mix_mono (frac_mem _) (h _) (h _)

lemma line_range {f : ℕ → ℝ} (h : ∀ i,f i ∈ Icc a b) (x : ℝ) :
    line f x ∈ Icc a b :=
  mix_range (frac_mem _) (h _) (h _)

end
end XorOpenProblems.PriceTable
