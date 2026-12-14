module

public import MaynardTaoAnalytic.InverseWitness

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Each row contains a trial, the exact eliminated polynomial,
a common multiplier, two exponential majorants and the upper
polynomial for the last integral. No inversion is taken on trust. -/
open Low

namespace RP
def moment (k : ℕ) : Z.Poly → RP
  | [] => 0
  | a::p => frac a (k+1) + moment (k+1) p

def average (p : RP) := (moment 0 p.num).divide p.den

lemma moment_val (p : Z.Poly) (k : ℕ) (x : ℝ) :
    (moment k p).ev x = ∫ t in I,t^k*Z.val t p := by
  induction p generalizing k with
  | nil => simp [Z.val,moment]
  | cons a p ih =>
    have he (t : ℝ) : t^k*Z.val t (a::p) = a*t^k+t^(k+1)*Z.val t p := by
      rw [Z.val];ring
    have h₁ : IntegrableOn (fun t : ℝ => a*t^k) I :=
      (by fun_prop : Continuous (fun t : ℝ => a*t^k)).continuousOn.integrableOn_Icc
    have h₂ : IntegrableOn (fun t : ℝ => t^(k+1)*Z.val t p) I :=
      ((continuous_id.pow _) |>.mul (Z.continuous_val p)).continuousOn.integrableOn_Icc
    simp_rw [he]
    rw [moment,ev_add,ev_frac _ (Nat.succ_pos k),integral_add h₁ h₂,integral_const_mul,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow,
      zero_pow (Nat.succ_ne_zero _),sub_zero,one_pow,Nat.cast_succ,ih]
    ring

lemma average_val (p : RP) (x : ℝ) : p.average.ev x = total1 p.ev := by
  rw [average,ev_divide _ p.den_pos,moment_val]
  simp only [pow_zero,one_mul,total1,ev,integral_div]

end RP

def scale := 1000000
def fixed (x : ℤ) : RP := RP.frac x scale
def real (x : ℤ) : ℝ := x/(scale:ℝ)

lemma fixed_val (a : ℤ) (x : ℝ) : (fixed a).ev x = real a := by
  rw [fixed,RP.ev_frac _ (by decide : 0 < scale)];rfl

structure Row where
  p : ℕ
  T : ℤ
  σ : ℤ
  q : ℤ
  r : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  m : ℤ
  ψ : RP
  upper : RP
  lower : RP
  bound : RP
  H : RP
  G : Family.Poly

namespace Row
variable (s : Row)
def data : Low.Data :=
  ⟨s.p,real s.T,real s.σ,real s.q,real s.r,real s.A,real s.B,real s.C,real s.m,s.ψ.ev⟩

def diag := 1 + fixed s.T*(fixed s.q-fixed s.r+fixed s.r*RP.X)
def potential := fixed s.A + RP.integer s.p*(fixed s.B*RP.X-fixed s.C*RP.X^2)
def linear := fixed s.A+fixed s.B*RP.X
def first := s.H*(1-fixed s.m*s.lower)-Family.cost s.ψ s.G
def second := 1-fixed s.q*RP.X+fixed s.r*RP.X^2-s.lower*s.linear
def third := 1-fixed s.q*RP.X-s.lower*(s.linear-fixed s.C*RP.X^2)
def fourth := s.bound*s.potential-s.upper
def last := fixed s.m*fixed s.T-
    RP.integer s.p*s.upper.atOne*(s.ψ^2*s.bound).average

def constants : Bool :=
  decide (0 < s.p) && decide (0 < s.T) && decide (0 ≤ s.σ) &&
  decide (0 ≤ s.r) && decide (s.r ≤ s.q) &&
  decide (0 < s.A) && decide (0 ≤ s.C) && decide (s.C ≤ s.B) && decide (0 < s.m)

def check (k : ℕ) : Bool :=
  s.constants && s.upper.barrier (fixed s.σ) k && s.lower.barrier (-fixed s.σ) k &&
  (s.H-1).nonneg k && Family.equation s.diag s.ψ s.H s.G &&
  s.first.nonneg k && s.second.nonneg k && s.third.nonneg k &&
  s.fourth.nonneg k && s.last.nonneg 0

end Row

end
end MaynardTaoAnalytic.Certificate

