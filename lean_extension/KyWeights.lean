module

public import KyScale
public import MaynardTaoAnalytic.LineScaling

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The two windows for insertion and deletion. We use unnormalized
sections, absorbing the section Jacobian into the deletion window. -/

def win (B : ℝ) (n : ℕ) (x : ℝ) :=
  (Ici (0:ℝ)).indicator (fun t => √(freq n)*phi B (freq n*t)) x

def weight (B : ℝ) (n : ℕ) (x : ℝ) := (1-x)^(n+2)*win B n x

def diag (B : ℝ) (n : ℕ) :=
  ∫ x in Icc 0 (width B n),win B n x ^ 2 * (1-x)^(n+3)

def extra (B : ℝ) (n : ℕ) :=
  ∫ x in Icc 0 (width B n),x*(win B n x ^ 2 * (1-x)^(n+3))

variable {n : ℕ} {B x t : ℝ}

lemma win_at (B : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    win B n x = √(freq n)*phi B (freq n*x) :=
  indicator_of_mem (show x ∈ Ici (0:ℝ) from hx) _

lemma win_support (s : Large B n) (hx : win B n x ≠ 0) : x ∈ Icc 0 (width B n/2) := by
  have h₀ : 0 ≤ x := mem_of_indicator_ne_zero hx
  rw [win_at B n h₀] at hx
  have h₁ : freq n*x ≤ B := le_of_not_gt fun h =>
    hx (by rw [phi_zero s.bpos.le h.le,mul_zero])
  exact ⟨h₀,(mul_le_mul_iff_right₀ (freq_pos n)).mp
    (by rw [←mul_div_assoc,width_mul];linarith only [h₁])⟩

lemma win_cut (s : Large B n) (hx : win B n x ≠ 0) : x ∈ Icc 0 (width B n) := by
  obtain ⟨h₁,h₂⟩ := win_support s hx
  exact ⟨h₁,by linarith only [h₂,s.pos]⟩

lemma win_bdd (B : ℝ) (n : ℕ) : BFn (win B n) :=
  ((BFn.const _).mul ((phi_bdd B).comp (u:=fun x : ℝ => freq n*x)
    (by fun_prop))).cut measurableSet_Ici

lemma win_limits (B : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ win B n x ∧ win B n x ≤ √(freq n) := by
  by_cases hx : 0 ≤ x
  · rw [win_at B n hx]
    exact ⟨mul_nonneg (sqrt_nonneg _) (phi_nn _ _),
      mul_le_of_le_one_right (sqrt_nonneg _) (phi_one _ _)⟩
  rw [win,indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx)]
  exact ⟨le_rfl,sqrt_nonneg _⟩

lemma weight_bdd (s : Large B n) : BFn (weight B n) := by
  refine ⟨(show Measurable (fun x : ℝ => (1-x)^(n+2)) by fun_prop).mul
    (win_bdd B n).meas,_,sqrt_nonneg (freq n),fun x => ?_⟩
  by_cases hx : win B n x = 0
  · simp [weight,hx,sqrt_nonneg]
  have ht := power_range s (win_cut s hx) (by omega : n+2≤n+3)
  have hw := win_limits B n x
  rw [weight,abs_of_nonneg (mul_nonneg (by linarith only [ht.1]) hw.1)]
  exact (mul_le_of_le_one_left hw.1 ht.2).trans hw.2

lemma win_sq (s : Large B n) :
    (∫ x in Icc 0 (width B n),win B n x^2) = rho B := by
  rw [rho,←width_mul n B,Low.scale_interval _ s.pos.le (freq_pos n).le,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [win_at B n hx.1,mul_pow,sq_sqrt (freq_pos n).le]

lemma win_first (s : Large B n) :
    freq n*(∫ x in Icc 0 (width B n),x*win B n x^2) = first B := by
  rw [first,←width_mul n B,Low.scale_interval _ s.pos.le (freq_pos n).le]
  apply congrArg (freq n * ·)
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [win_at B n hx.1,mul_pow,sq_sqrt (freq_pos n).le]
  ring

lemma win_overlap (s : Large B n) :
    (∫ x in Icc 0 (width B n),win B n x*(√(freq n)/(1+freq n*x))) = overlap B := by
  rw [overlap,←width_mul n B,Low.scale_interval _ s.pos.le (freq_pos n).le,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [win_at B n hx.1]
  linear_combination (phi B (freq n*x)/(1+freq n*x)) * (Real.sq_sqrt (freq_pos n).le)

lemma win_cont (B : ℝ) (n : ℕ) (t : ℝ) :
    ContinuousOn (win B n) (Icc 0 t) := by
  exact (show Continuous (fun x => √(freq n)*phi B (freq n*x)) by fun_prop).continuousOn.congr
    (fun x hx => win_at _ _ hx.1)

end
end XorOpenProblems.Ky
