module

public import MaynardTaoAnalytic.ArrayMoments

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Convolution along a segment of fixed total. Multiply the
coefficients by factorials, convolve, then divide by the new
factorials. This is a beta integral, including the boundary T = 0. -/
open Set Certificate Grid Relative
namespace Angular

def weights (w : ℕ → ℕ) (i : ℕ) : Table → Table
  | [] => []
  | a::p => Z.scale (w i) a :: weights w (i+1) p

def fac (i : ℕ) (p : Table) := weights Nat.factorial i p
def unitD := (64:ℕ).factorial
def undo (i : ℕ) (p : Table) := weights (fun n => unitD/n.factorial) i p

lemma weights_add (w : ℕ → ℕ) (p q : Table) (x y : ℝ) (i : ℕ) :
    val x y (weights w i (add p q)) =
      val x y (weights w i p)+val x y (weights w i q) := by
  induction p generalizing i q with
  | nil => simp [add,weights,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,weights,val]
    | cons b q =>
      rw [add,weights,weights,weights,val,val,val,Z.val_scale,Z.val_add,Z.val_scale,Z.val_scale,ih];ring

lemma weights_timesX (w : ℕ → ℕ) (a : Z.Poly) (q : Table) (x y : ℝ) (i : ℕ) :
    val x y (weights w i (timesX a q)) = Z.val x a*val x y (weights w i q) := by
  induction q generalizing i with
  | nil => simp [timesX,weights,val]
  | cons b q ih =>
    rw [timesX,weights,weights,val,val,Z.val_scale,Z.val_times,Z.val_scale,ih];ring

lemma beta_single {R : ℝ} (hr : 0 ≤ R) (z : ℝ) (q : Table) (i j : ℕ)
    (hn : i+j+q.length ≤ 64) :
    R^(i+j+1)*(i.factorial:ℝ)*val z R (undo (i+j+1) (fac j q)) =
      unitD * ∫ u in Icc 0 R,u^i*((R-u)^j*val z (R-u) q) := by
  induction q generalizing j with
  | nil => simp [fac,undo,weights,val]
  | cons b q ih =>
    rw [List.length_cons] at hn
    have he : (fun u : ℝ => u^i*((R-u)^j*val z (R-u) (b::q))) =
        fun u => Z.val z b*(u^i*(R-u)^j)+u^i*((R-u)^(j+1)*val z (R-u) q) := by
      funext u;rw [val];ring
    have ha : IntegrableOn (fun u => Z.val z b*(u^i*(R-u)^j)) (Icc 0 R) :=
      (by fun_prop : Continuous (fun u : ℝ => Z.val z b*(u^i*(R-u)^j))).continuousOn.integrableOn_Icc
    have hv : Continuous (fun u => val z (R-u) q) :=
      (continuous_val q).comp (by fun_prop : Continuous (fun u => (z,R-u)))
    have hb : IntegrableOn (fun u => u^i*((R-u)^(j+1)*val z (R-u) q)) (Icc 0 R) :=
      (by fun_prop : Continuous (fun u : ℝ => u^i*((R-u)^(j+1)*val z (R-u) q))).continuousOn.integrableOn_Icc
    have hi := ih (j+1) (by omega)
    rw [he,integral_add ha hb,integral_const_mul,beta hr,mul_add (unitD:ℝ),← hi]
    have hd : (i+j+1).factorial ∣ unitD := Nat.factorial_dvd_factorial (by omega)
    unfold fac undo
    rw [weights,weights,val,Z.val_scale,Z.val_scale,Int.cast_natCast,
      Nat.cast_div hd (by positivity),Int.cast_natCast,
      show i+(j+1)+1=i+j+1+1 by omega,pow_succ R (i+j+1)]
    ring

end Angular

end
end MaynardTaoAnalytic.Quartic

