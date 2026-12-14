module

public import MaynardTaoAnalytic.TensorComparison

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A small exact polynomial calculus for the interval certificates.
Coefficients are in ascending order. All arithmetic is evaluated by
the Lean kernel. -/
namespace Z
abbrev Poly := List ℤ

def val (x : ℝ) : Poly → ℝ
  | [] => 0
  | a::p => a+x*val x p

def add : Poly → Poly → Poly
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::add p q

def scale (a : ℤ) : Poly → Poly
  | [] => []
  | b::q => (a*b)::scale a q

def times : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => add (scale a q) (0::times p q)

def zero : Poly → Bool
  | [] => true
  | a::p => decide (a = 0) && zero p

def nonneg : Poly → Bool
  | [] => true
  | a::p => decide (0 ≤ a) && nonneg p

lemma val_add (x : ℝ) (p q : Poly) : val x (add p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => rw [add,val,val,val,ih,Int.cast_add];ring

lemma val_scale (x : ℝ) (a : ℤ) (q : Poly) : val x (scale a q) = a*val x q := by
  induction q with
  | nil => simp [scale,val]
  | cons b q ih => rw [scale,val,val,ih,Int.cast_mul];ring

lemma val_times (x : ℝ) (p q : Poly) : val x (times p q) = val x p*val x q := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih => rw [times,val_add,val_scale,val,val,ih,Int.cast_zero];ring

lemma val_zero (x : ℝ) {p : Poly} (h : zero p = true) : val x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [zero,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [val,h.1,ih h.2]

lemma val_nonneg {x : ℝ} (hx : 0 ≤ x) {p : Poly} (h : nonneg p = true) :
    0 ≤ val x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [val]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

lemma continuous_val (p : Poly) : Continuous (fun x => val x p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => simp only [val];fun_prop

lemma differentiable_val (p : Poly) : Differentiable ℝ (fun x => val x p) := by
  induction p with
  | nil => exact differentiable_const _
  | cons a p ih => simp only [val];fun_prop

/-- An affine substitution with a common factor 2 to the power of
the list length. The second component keeps that factor explicitly. -/
def half (j : ℤ) : Poly → Poly × ℤ
  | [] => ([],1)
  | a::p =>
    let (q,d) := half j p
    (add (2*a*d::q) (scale j q),2*d)

lemma half_correct (x : ℝ) (j : ℤ) (p : Poly) :
    0 < (half j p).2 ∧ val x (half j p).1 = ((half j p).2:ℝ)*val ((x+j)/2) p := by
  induction p with
  | nil => norm_num [half,val]
  | cons a p ih =>
    simp only [half,Int.cast_mul,Int.cast_ofNat]
    refine ⟨mul_pos (by decide) ih.1,?_⟩
    rw [val_add,val_scale,val,val,ih.2];push_cast;ring

/-- Test nonnegativity of the running sums. -/
def prefixOK (s : ℤ) : Poly → Bool
  | [] => decide (0 ≤ s)
  | a::p => decide (0 ≤ s+a) && prefixOK (s+a) p

lemma prefix_correct {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    {s : ℤ} {p : Poly} (h : prefixOK s p = true) : 0 ≤ s+val x p := by
  induction p generalizing s with
  | nil =>
    rw [prefixOK,decide_eq_true_eq] at h
    simpa [val] using (show (0:ℝ) ≤ s by exact_mod_cast h)
  | cons a p ih =>
    rw [prefixOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have h₁ := ih h.2
    have h₂ : (0:ℝ) ≤ (↑(s+a):ℝ) := by exact_mod_cast h.1
    rw [val]
    push_cast at h₁ h₂
    linarith only [mul_nonneg hx.1 h₁,mul_nonneg (sub_nonneg.mpr hx.2) h₂]

def check : ℕ → Poly → Bool
  | 0,p => prefixOK 0 p
  | k+1,p => if prefixOK 0 p then true else
      check k (half 0 p).1 && check k (half 1 p).1

theorem certified {k : ℕ} {p : Poly} (h : check k p = true) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,0 ≤ val x p := by
  induction k generalizing p with
  | zero =>
    intro x hx;simpa using prefix_correct hx (s:=0) (p:=p) h
  | succ k ih =>
    intro x hx
    rw [check] at h
    split at h
    · rename_i ht
      simpa using prefix_correct hx ht
    rw [Bool.and_eq_true] at h
    have hh (j : ℤ) (hj : check k (half j p).1 = true)
        (hx' : 2*x-j ∈ Set.Icc (0:ℝ) 1) : 0 ≤ val x p := by
      have hu := ih hj _ hx'
      obtain ⟨h₁,h₂⟩ := half_correct (2*x-j) j p
      rw [h₂,show (2*x-j+j)/2 = x by ring] at hu
      exact nonneg_of_mul_nonneg_right hu (by exact_mod_cast h₁)
    rcases le_total x (1/2) with hl|hl
    · apply hh 0 h.1
      constructor <;> push_cast <;> linarith [hx.1]
    apply hh 1 h.2
    constructor <;> push_cast <;> linarith [hx.2]

end Z

end
end MaynardTaoAnalytic.Certificate

