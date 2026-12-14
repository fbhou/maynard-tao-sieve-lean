module

public import MaynardTaoAnalytic.ArrayBasis

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Common integer denominator for integration along a line. -/
open Certificate Set
namespace Grid

def primitive (d i : ℕ) : Table → Table
  | [] => []
  | a::p => Z.scale (d/(i+1) : ℕ) a::primitive d (i+1) p

lemma primitive_val (p : Table) (i d : ℕ) (x y : ℝ)
    (hd : ∀ j < i+p.length,j+1 ∣ d) :
    val x y (primitive d i p) =
      d * ∫ u in Icc (0:ℝ) 1,u^i*val x (u*y) p := by
  induction p generalizing i with
  | nil => simp [val,primitive]
  | cons a p ih =>
    have h₀ : i+1 ∣ d := hd i (by simp)
    have h₁ := ih (i+1) (by intro j hj;apply hd;simp only [List.length_cons];omega)
    have he (u : ℝ) : u^i*val x (u*y) (a::p) =
        Z.val x a * u^i + y * (u^(i+1)*val x (u*y) p) := by rw [val];ring
    have ha : Continuous (fun u : ℝ => Z.val x a * u^i) := by fun_prop
    have hv : Continuous (fun u : ℝ => val x (u*y) p) :=
      (continuous_val p).comp (by fun_prop : Continuous (fun u : ℝ => (x,u*y)))
    have hb : Continuous (fun u : ℝ => y * (u^(i+1)*val x (u*y) p)) := by fun_prop
    simp_rw [he]
    rw [integral_add ha.continuousOn.integrableOn_Icc hb.continuousOn.integrableOn_Icc,
      integral_const_mul,integral_const_mul,primitive,val,Z.val_scale,h₁,
      Int.cast_natCast,Nat.cast_div h₀ (by positivity)]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow,
      one_pow,zero_pow (Nat.succ_ne_zero _)]
    push_cast;ring

def denom (p : Table) := p.length.factorial
def avg (p : Table) := primitive (denom p) 0 p

lemma avg_val (x y : ℝ) (p : Table) : val x y (avg p) =
    denom p * ∫ u in Icc (0:ℝ) 1,val x (u*y) p := by
  rw [avg,primitive_val]
  · simp
  intro j hj
  exact Nat.dvd_factorial (by omega) (by omega)

end Grid

end
end MaynardTaoAnalytic.Quartic

