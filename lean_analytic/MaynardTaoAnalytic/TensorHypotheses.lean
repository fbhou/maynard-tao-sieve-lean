module

public import MaynardTaoAnalytic.OneDirection

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Four scalar tests for the comparison in dimensions at least four.
The shift of the corner form depends only on the length of the fiber. -/
open Set Relative

structure Data where
  p : ℝ
  T : ℝ
  σ : ℝ
  q : ℝ
  r : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  m : ℝ
  ψ : ℝ → ℝ

namespace Data
variable (s : Data)

def pot (x : ℝ) := s.B*x-s.C*x^2
def V (x : ℝ) := s.A+s.p*s.pot x
def d (L : ℝ) := 1+s.T*(s.q-s.r+s.r*L)
def scalar (x : ℝ) := s.ψ x ^ 2 * exp (s.σ*x) / s.V x

structure Valid (s : Data) : Prop where
  ppos : 0 < s.p
  tpos : 0 < s.T
  sig : 0 ≤ s.σ
  apos : 0 < s.A
  pos : 0 < s.m
  bge : s.C ≤ s.B
  cpos : 0 ≤ s.C
  reg : Append.Nice s.ψ
  first : ∀ L ∈ I,Covers (s.d L) (s.m*exp (-(s.σ*L))) (dil s.ψ L)
  second : ∀ x ∈ I,s.A+s.B*x ≤ exp (s.σ*x)*(1-s.q*x+s.r*x^2)
  third : ∀ x ∈ I,s.A+s.B*x-s.C*x^2 ≤ exp (s.σ*x)*(1-s.q*x)
  fourth : s.p*exp s.σ*total1 s.scalar ≤ s.m*s.T

def W0 := I.indicator s.pot
def V0 := I.indicator (fun x => exp (s.σ*x/2)*s.ψ x)
def Z0 := I.indicator (fun x => exp (s.σ*x/2)*s.ψ x/s.V x)

lemma W0_bdd : BFn s.W0 := by
  apply BFn.nice;unfold pot;constructor <;>fun_prop

variable {s} (h : Valid s)
include h

lemma Valid.pot_pos {x : ℝ} (hx : x ∈ I) : 0 ≤ s.pot x := by
  unfold pot
  nlinarith [mul_le_mul_of_nonneg_right h.bge hx.1,
    mul_le_mul_of_nonneg_left (show x^2 ≤ x by nlinarith [hx.1,hx.2]) h.cpos]

lemma Valid.V_pos {x : ℝ} (hx : x ∈ I) : 0 < s.V x :=
  add_pos_of_pos_of_nonneg h.apos (mul_nonneg h.ppos.le (h.pot_pos hx))

lemma Valid.V0_bdd : BFn s.V0 := by
  apply BFn.nice
  exact ⟨(Measurable.exp (by fun_prop)).mul h.reg.meas,
    ContinuousOn.mul (by fun_prop) h.reg.cont⟩

lemma Valid.Z0_bdd : BFn s.Z0 := by
  apply BFn.nice
  exact ⟨((Measurable.exp (by fun_prop)).mul h.reg.meas).div (by unfold V pot;fun_prop),
    ContinuousOn.div (ContinuousOn.mul (by fun_prop) h.reg.cont)
      (by unfold V pot;fun_prop) (fun _ hx => (h.V_pos hx).ne')⟩

omit h in
lemma cost (s : Data) : ip s.V0 s.Z0 = total1 s.scalar := by
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [V0,Z0,indicator_of_mem (show x ∈ I from hx),scalar]
  rw [show exp (s.σ*x) = exp (s.σ*x/2)*exp (s.σ*x/2) by rw [← exp_add];congr 1;ring]
  ring

lemma Valid.direction :
    ∃ e,BFn e ∧ size e = 1 ∧ ∀ f,BFn f →
    exp s.σ/s.m * (ip s.V0 f)^2 ≤
      (s.T*s.A/s.p)*(ip e f)^2 + s.T*weighted s.W0 f := by
  have hw (x) (hx : x ∈ I) : 0 ≤ s.W0 x := by
    rw [W0,indicator_of_mem hx];exact h.pot_pos hx
  have he (x) (hx : x ∈ I) : s.V0 x = (s.A+s.p*s.W0 x)*s.Z0 x := by
    rw [V0,Z0,W0,indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx]
    exact (mul_div_cancel₀ _ (h.V_pos hx).ne').symm
  obtain ⟨e,h₁,h₂,h₃⟩ := Low.direction s.W0_bdd hw h.Z0_bdd h.apos h.ppos he
  refine ⟨e,h₁,h₂,fun f hf => ?_⟩
  have hp := h.ppos
  have hm := h.pos
  have h₀ := h₃ f hf
  rw [s.cost] at h₀
  have hl := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ exp s.σ/s.m by positivity)
  have hx : exp s.σ/s.m * total1 s.scalar ≤ s.T/s.p := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hm hp]
    linarith [h.fourth]
  have hn := add_nonneg (mul_nonneg h.apos.le (sq_nonneg (ip e f)))
    (mul_nonneg h.ppos.le (bracket_nonneg hw f))
  rw [← mul_assoc (exp _/_) (total1 s.scalar)] at hl
  exact (hl.trans (mul_le_mul_of_nonneg_right hx hn)).trans_eq (by field_simp)

lemma Valid.curve {x y : ℝ} (hx : x ∈ I) (hy : 0 ≤ y) (hy' : y ≤ x^2) :
    s.A+s.B*x-s.C*y ≤ exp (s.σ*x)*(1-s.q*x+s.r*x^2-s.r*y) := by
  by_cases he : x = 0
  · have hz : y = 0 := by subst x;nlinarith
    simpa [hz] using h.second x hx
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero he)
  linarith only [mul_le_mul_of_nonneg_left (h.second x hx) (sub_nonneg.mpr hy'),
    mul_le_mul_of_nonneg_left (h.third x hx) hy]

end Data

end
end MaynardTaoAnalytic.Low

