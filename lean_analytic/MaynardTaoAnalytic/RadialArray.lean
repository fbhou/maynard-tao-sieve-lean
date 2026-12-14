module

public import MaynardTaoAnalytic.ArrayProduct
public import MaynardTaoAnalytic.MovingIntegrals

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The radial coefficients of a polynomial under a linear
functional with homogeneous monomial values. -/
open Certificate Relative
namespace Grid

structure Linear2 (A : Binary → ℝ) : Prop where
  zero : A (fun _ _ => 0) = 0
  add : ∀ {f g},R2 f → R2 g → A (fun x y => f x y+g x y) = A f+A g
  scale : ∀ (c : ℝ) (f : Binary),A (fun x y => c*f x y) = c*A f

def adjust (w : ℕ → ℤ) (i : ℕ) : Z.Poly → Z.Poly
  | [] => []
  | a::p => (a*w i)::adjust w (i+1) p

def collect (w : ℕ → ℕ → ℤ) (j : ℕ) : Table → Z.Poly
  | [] => []
  | a::p => Z.add (adjust (fun i => w i j) 0 a) (0::collect w (j+1) p)

def shift : ℕ → Z.Poly → Z.Poly
  | 0,p => p
  | n+1,p => 0::shift n p

lemma shift_val (x : ℝ) (p : Z.Poly) (n : ℕ) :
    Z.val x (shift n p) = x^n*Z.val x p := by
  induction n with
  | zero => rw [shift,pow_zero,one_mul]
  | succ n ih => rw [shift,Z.val,ih,pow_succ,Int.cast_zero];ring

lemma reg_val (p : Table) : R2 (fun x y => val x y p) := R2.cont (f:=fun x y => val x y p) (continuous_val p)

variable {A : Binary → ℝ} {w : ℕ → ℕ → ℤ} {R : ℝ} {N k : ℕ}

lemma Linear2.mono (hA : Linear2 A)
    (h : ∀ i j,i+j ≤ N → A (fun x y => x^i*y^j) = (w i j:ℝ)*R^(i+j+k))
    (p : Z.Poly) (i j : ℕ) (hn : i+j+p.length ≤ N+1) :
    A (fun x y => x^i*y^j*Z.val x p) =
      R^(i+j+k) * Z.val R (adjust (fun l => w l j) i p) := by
  induction p generalizing i with
  | nil => simp [Z.val,adjust,hA.zero]
  | cons a p ih =>
    have he : (fun x y : ℝ => x^i*y^j*Z.val x (a::p)) =
        (fun x y => (a:ℝ)*(x^i*y^j)+x^(i+1)*y^j*Z.val x p) := by
      funext x y;rw [Z.val];ring
    have hf : R2 (fun x y : ℝ => (a:ℝ)*(x^i*y^j)) :=
      fun hx hy => (BFn.const _).mul ((bPow hx _).mul (bPow hy _))
    have hg : R2 (fun x y : ℝ => x^(i+1)*y^j*Z.val x p) :=
      fun hx hy => ((bPow hx _).mul (bPow hy _)).mul (R1.cont (Z.continuous_val _) hx)
    rw [List.length_cons] at hn
    rw [he,hA.add hf hg,hA.scale,h _ _ (by omega),ih (i+1) (by omega),
      adjust,Z.val,Int.cast_mul,show i+1+j+k = i+j+k+1 by omega,pow_succ]
    ring

lemma Linear2.radial (hA : Linear2 A)
    (h : ∀ i j,i+j ≤ N → A (fun x y => x^i*y^j) = (w i j:ℝ)*R^(i+j+k))
    (p : Table) (j : ℕ) (hn : j+p.length+width p ≤ N+1) :
    A (fun x y => y^j*val x y p) =
      R^(j+k) * Z.val R (collect w j p) := by
  induction p generalizing j with
  | nil => simp [val,collect,Z.val,hA.zero]
  | cons a p ih =>
    have he : (fun x y : ℝ => y^j*val x y (a::p)) =
        fun x y => x^0*y^j*Z.val x a+y^(j+1)*val x y p := by
      funext x y;rw [val];ring
    have hf : R2 (fun x y : ℝ => x^0*y^j*Z.val x a) :=
      fun hx hy => ((bPow hx _).mul (bPow hy _)).mul (R1.cont (Z.continuous_val _) hx)
    have hg : R2 (fun x y : ℝ => y^(j+1)*val x y p) :=
      fun hx hy => (bPow hy _).mul (reg_val _ hx hy)
    rw [List.length_cons,width] at hn
    rw [he,hA.add hf hg,hA.mono h _ _ _ (by omega),ih (j+1) (by omega),
      collect,Z.val_add,Z.val,Int.cast_zero,zero_add,zero_add,
      show j+1+k = j+k+1 by omega,pow_succ]
    ring

theorem Linear2.compute (hA : Linear2 A)
    (h : ∀ i j,i+j ≤ N → A (fun x y => x^i*y^j) = (w i j:ℝ)*R^(i+j+k))
    (p : Table) (hn : p.length+width p ≤ N+1) :
    A (fun x y => val x y p) = Z.val R (shift k (collect w 0 p)) := by
  rw [shift_val]
  simpa only [pow_zero,one_mul,zero_add] using hA.radial h p 0 (by simpa using hn)

end Grid

end
end MaynardTaoAnalytic.Quartic

