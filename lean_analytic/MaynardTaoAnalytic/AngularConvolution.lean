module

public import MaynardTaoAnalytic.AngularBeta

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Multiplication in the factorial basis computes a full beta
convolution. The signed row packing is compatible with the final
diagonal change of basis. -/
open Set Certificate Grid
namespace Angular

lemma weights_unpack (p : Table) (b : ℤ) (l : ℕ)
    (h : 2*size p < b) (h' : width p ≤ l) (w : ℕ → ℕ) (i : ℕ) (x y : ℝ) :
    val x y (weights w i (unpack b l (pack b p))) = val x y (weights w i p) := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    rw [size] at h;rw [width] at h'
    have ha := sizeRow_nn a
    have hp := size_nn p
    rw [pack,unpack,weights,weights,val,val,Z.val_scale,Z.val_scale,
      decode_correct _ (by omega) (by omega),ih (by omega) (by omega)]

lemma weights_times (p q : Table) (w : ℕ → ℕ) (i : ℕ) (x y : ℝ) :
    val x y (weights w i (times p q)) = val x y (weights w i (Grid.mul p q)) := by
  change val x y (weights w i (unpack _ _ (Z.times _ _))) = _
  rw [← pack_mul]
  apply weights_unpack _ _ _ _ (width_mul p q)
  unfold radix;have := size_mul p q;omega

def result (p q : Table) (i j : ℕ) := undo (i+j+1) (times (fac i p) (fac j q))

lemma full_convolution {R : ℝ} (hr : 0 ≤ R) (z : ℝ) (p q : Table) (i j : ℕ)
    (hn : i+j+p.length+q.length ≤ 64) :
    R^(i+j+1)*val z R (result p q i j) =
      unitD * ∫ u in Icc 0 R,(u^i*val z u p)*((R-u)^j*val z (R-u) q) := by
  induction p generalizing i with
  | nil =>
    unfold result fac undo
    rw [weights]
    simp only [times,pack,Z.times,unpack,weights,val,mul_zero,zero_mul,integral_zero]
  | cons a p ih =>
    rw [List.length_cons] at hn
    have he : (fun u : ℝ => (u^i*val z u (a::p))*((R-u)^j*val z (R-u) q)) =
        fun u => Z.val z a*(u^i*((R-u)^j*val z (R-u) q)) +
          (u^(i+1)*val z u p)*((R-u)^j*val z (R-u) q) := by
      funext u;rw [val];ring
    have hv : Continuous (fun u => val z (R-u) q) :=
      (continuous_val q).comp (by fun_prop : Continuous (fun u => (z,R-u)))
    have hw : Continuous (fun u => val z u p) :=
      (continuous_val p).comp (by fun_prop : Continuous (fun u : ℝ => (z,u)))
    have ha : IntegrableOn (fun u => Z.val z a*(u^i*((R-u)^j*val z (R-u) q))) (Icc 0 R) := by
      apply ContinuousOn.integrableOn_Icc;fun_prop
    have hb : IntegrableOn (fun u => (u^(i+1)*val z u p)*((R-u)^j*val z (R-u) q)) (Icc 0 R) := by
      apply ContinuousOn.integrableOn_Icc;fun_prop
    have hi := ih (i+1) (by omega)
    have hh := beta_single hr z q i j (by omega)
    rw [he,integral_add ha hb,integral_const_mul,mul_add (unitD:ℝ),
      mul_left_comm (unitD:ℝ) (Z.val z a),← hh,← hi]
    unfold result fac undo
    simp only [weights_times]
    rw [weights,Grid.mul,weights_add,weights_timesX,
      weights,val]
    simp only [Z.val_scale,Z.val,mul_zero,zero_add]
    rw [show i+1+j+1=i+j+1+1 by omega,pow_succ R (i+j+1)]
    push_cast;ring

end Angular

end
end MaynardTaoAnalytic.Quartic

