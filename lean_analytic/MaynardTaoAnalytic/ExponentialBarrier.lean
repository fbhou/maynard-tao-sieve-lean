module

public import MaynardTaoAnalytic.ParametricPolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Rational upper bounds for both signs of the exponential. A
differential inequality on the unit interval is checked exactly. -/
open Set Low

namespace Z
def derivative : Poly → Poly
  | [] => []
  | _a::p => add p (0::derivative p)

def atZero : Poly → ℤ
  | [] => 0
  | a::_ => a

def atOne : Poly → ℤ
  | [] => 0
  | a::p => a + atOne p

lemma atZero_val (p : Poly) : (atZero p:ℝ) = val 0 p := by cases p <;>simp [atZero,val]
lemma atOne_val (p : Poly) : (atOne p:ℝ) = val 1 p := by
  induction p with
  | nil => simp [atOne,val]
  | cons a p ih => rw [atOne,Int.cast_add,ih,val,one_mul]

lemma hasDeriv (p : Poly) (x : ℝ) :
    HasDerivAt (fun t => val t p) (val x (derivative p)) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [derivative,val_add,val,Int.cast_zero,zero_add]
    simpa only [one_mul,val] using! h

end Z

namespace RP
def derivative (p : RP) : RP := ⟨Z.derivative p.num,p.pred⟩
def atZero (p : RP) : RP := ⟨[Z.atZero p.num],p.pred⟩
def atOne (p : RP) : RP := ⟨[Z.atOne p.num],p.pred⟩
def constTerm (p : RP) (k : ℕ) := (p.atZero - 1).nonneg k
def barrier (p σ : RP) (k : ℕ) := p.constTerm k && (p.derivative-σ*p).nonneg k

@[simp] lemma atZero_val (p : RP) (x : ℝ) : p.atZero.ev x = p.ev 0 := by
  simp only [atZero,ev,Z.val,mul_zero,add_zero,Z.atZero_val];rfl

@[simp] lemma atOne_val (p : RP) (x : ℝ) : p.atOne.ev x = p.ev 1 := by
  simp only [atOne,ev,Z.val,mul_zero,add_zero,Z.atOne_val];rfl

lemma hasDeriv (p : RP) (x : ℝ) : HasDerivAt p.ev (p.derivative.ev x) x :=
  (Z.hasDeriv _ _).div_const _

theorem majorant {p σ : RP} {k : ℕ} {s : ℝ}
    (hs : ∀ x,σ.ev x = s) (hc : p.barrier σ k = true) :
    ∀ x ∈ I,exp (s*x) ≤ p.ev x := by
  rw [barrier,Bool.and_eq_true] at hc
  have hz : 1 ≤ p.ev 0 := by
    have h := RP.le hc.1 (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)
    rwa [ev_one,atZero_val] at h
  let F := fun x => p.ev x*exp (-(s*x))
  have hF (x : ℝ) : HasDerivAt F ((p.derivative.ev x-s*p.ev x)*exp (-(s*x))) x := by
    convert (p.hasDeriv x).mul (((hasDerivAt_id' x).const_mul s).neg.exp) using 1
    simp only [Pi.neg_apply];ring
  have hm : MonotoneOn F I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hF t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF t).differentiableAt.differentiableWithinAt
    intro t ht
    have h := RP.le hc.2 (interior_subset ht)
    rw [ev_mul,hs] at h
    rw [(hF t).deriv]
    exact mul_nonneg (sub_nonneg.mpr h) (exp_pos _).le
  intro x hx
  have h := hm (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩) hx hx.1
  unfold F at h
  rw [mul_zero,neg_zero,exp_zero,mul_one,exp_neg,← div_eq_mul_inv] at h
  simpa using (le_div_iff₀ (exp_pos _)).mp (hz.trans h)

end RP

end
end MaynardTaoAnalytic.Certificate

