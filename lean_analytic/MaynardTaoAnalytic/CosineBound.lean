module

public import MaynardTaoAnalytic.ArrayBasis

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform norm certificates on the square. Evaluate in the
basis cos(n θ) instead of powers of (1+cos θ)/2. -/
open Certificate
namespace Grid

def mode (θ : ℝ) (i : ℕ) := Real.cos (i*θ)
def weight (θ : ℝ) := (1+Real.cos θ)/2

lemma mode_step (θ : ℝ) (i : ℕ) :
    mode θ i+2*mode θ (i+1)+mode θ (i+2) = 4*weight θ*mode θ (i+1) := by
  have h : mode θ i+mode θ (i+2) = 2*Real.cos θ*mode θ (i+1) := by
    unfold mode;push_cast
    rw [show ((i:ℝ)+2)*θ = ((i:ℝ)+1)*θ+θ by ring,cos_add]
    conv_lhs =>
      lhs
      rw [show (i:ℝ)*θ=((i:ℝ)+1)*θ-θ by ring,cos_sub]
    ring
  unfold weight
  linarith

lemma mode_zero (θ : ℝ) : mode θ 0 = 1 := by simp [mode]
lemma weight_exists {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ θ,weight θ=x := by
  have hx' : -1 ≤ 2*x-1 := by linarith [hx.1]
  have hx'' : 2*x-1 ≤ 1 := by linarith [hx.2]
  exact ⟨Real.arccos (2*x-1),by rw [weight,Real.cos_arccos hx' hx''];ring⟩

def stepCos (p : Table) : Table :=
  match p with
  | [] => []
  | a::q => add (add ([]::a::q) (scale 2 (a::q))) (add [[],a] q)

def cosY : Table → Table
  | [] => []
  | a::p => add [Z.scale (4^(p.length+1)) a] (stepCos (cosY p))

def sizeRow : Z.Poly → ℤ
  | [] => 0
  | a::p => |a|+sizeRow p
def size : Table → ℤ
  | [] => 0
  | a::p => sizeRow a+size p

variable (u : ℕ → ℝ) (θ : ℝ)

lemma read_modes (p : Table) (i : ℕ) :
    read u (mode θ) i p + 2*read u (mode θ) (i+1) p + read u (mode θ) (i+2) p =
      4*weight θ *read u (mode θ) (i+1) p := by
  induction p generalizing i with
  | nil => simp [read]
  | cons a p ih =>
    rw [read,read,read]
    linear_combination row u 0 a * mode_step θ i + ih (i+1)

lemma stepCos_val (p : Table) : read u (mode θ) 0 (stepCos p) =
    4*weight θ * read u (mode θ) 0 p := by
  cases p with
  | nil => simp [read,stepCos]
  | cons a p =>
    rw [stepCos,read_add,read_add,read_add,read_scale]
    simp only [read,row,mode_zero,show mode θ 1 = Real.cos θ by simp [mode],Int.cast_ofNat]
    unfold weight
    have hh := read_modes u θ p 0
    unfold weight at hh
    linear_combination hh

lemma cosY_read (p : Table) : read u (mode θ) 0 (cosY p) =
    4^p.length * read u (weight θ ^ ·) 0 p := by
  have h (i : ℕ) (q : Table) : read u (weight θ ^ ·) i q =
      weight θ^i*read u (weight θ ^ ·) 0 q := by
    induction q generalizing i with
    | nil => simp [read]
    | cons a q ih =>
      rw [read,read,ih (i+1),ih (0+1),pow_zero,pow_one,pow_succ];ring
  induction p with
  | nil => simp [cosY,read]
  | cons a p ih =>
    rw [cosY,read_add,stepCos_val,ih,read,read,read,row_scale,mode_zero,List.length_cons,
      h (0+1) p]
    push_cast;ring

lemma abs_row (p : Z.Poly) (i : ℕ) : |row (mode θ) i p| ≤ (sizeRow p:ℝ) := by
  induction p generalizing i with
  | nil => simp [row,sizeRow]
  | cons a p ih =>
    rw [row,sizeRow,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma abs_read (φ : ℝ) (p : Table) (i : ℕ) :
    |read (mode θ) (mode φ) i p| ≤ (size p:ℝ) := by
  induction p generalizing i with
  | nil => simp [read,size]
  | cons a p ih =>
    rw [read,size,Int.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (abs_row θ a _)

def radius (p : Table) := size (cosY (swap (cosY p)))
def factor (p : Table) : ℤ := 4^((swap (cosY p)).length+p.length)

lemma factor_pos (p : Table) : 0 < (factor p:ℝ) := by unfold factor;positivity

theorem cosine_bound (p : Table) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (factor p:ℝ)*|val x y p| ≤ (radius p:ℝ) := by
  obtain ⟨φ,rfl⟩ := weight_exists hx
  obtain ⟨θ,rfl⟩ := weight_exists hy
  have h := abs_read θ φ (cosY (swap (cosY p))) 0
  rw [cosY_read,read_swap,cosY_read,ordinary,← mul_assoc,← pow_add] at h
  rw [radius,← abs_of_pos (factor_pos p),← abs_mul,factor]
  push_cast;exact h

end Grid

end
end MaynardTaoAnalytic.Quartic

