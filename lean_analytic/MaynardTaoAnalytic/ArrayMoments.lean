module

public import MaynardTaoAnalytic.RadialArray
public import MaynardTaoAnalytic.Tetrahedron

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact radial moments of arrays, including fixed powers of the
coordinates or the slack in the triangular section. -/
open Certificate Relative
namespace Grid

def weight2 (R : ℝ) (a b k : ℕ) (x y : ℝ) :=
  x^a*y^b*(R-x-y)^k
def weightA (R : ℝ) (a b k : ℕ) (d : ℕ) (f : Binary) :=
  (d:ℝ)*wedge R (fun x y => weight2 R a b k x y*f x y)

lemma reg_weight (R : ℝ) (a b k : ℕ) : R2 (weight2 R a b k) :=
  fun hx hy => ((bPow hx _).mul (bPow hy _)).mul (bPow (((BFn.const _).sub hx).sub hy) _)

lemma linear_weight (R : ℝ) (a b k d : ℕ) : Linear2 (weightA R a b k d) := by
  have hc {f : Binary} (hf : R2 f) : R2 (fun x y => weight2 R a b k x y*f x y) :=
    fun hx hy => (reg_weight _ _ _ _ hx hy).mul (hf hx hy)
  constructor
  · simp [weightA]
  · intro f g hf hg
    simp only [weightA,mul_add]
    rw [wedge_add (hc hf) (hc hg),mul_add]
  intro c f
  simp only [weightA]
  simp_rw [mul_left_comm (weight2 R a b k _ _) c _]
  rw [wedge_scale];ring

def massDen (N a b k : ℕ) := (N+(a+b+k+2)).factorial

def massCoeff (N a b k i j : ℕ) : ℤ :=
  ((i+a).factorial*(j+b).factorial*k.factorial*
    (massDen N a b k / (i+a+(j+b)+k+2).factorial) : ℕ)

def massArray (N a b k : ℕ) (p : Table) : Z.Poly :=
  shift (a+b+k+2) (collect (massCoeff N a b k) 0 p)

lemma mass_power {R : ℝ} (h : 0 ≤ R) (N a b k i j : ℕ) (hn : i+j ≤ N) :
    weightA R a b k (massDen N a b k) (fun x y => x^i*y^j) =
      (massCoeff N a b k i j:ℝ)*R^(i+j+(a+b+k+2)) := by
  have he : (fun x y : ℝ => weight2 R a b k x y*(x^i*y^j)) =
      fun x y => x^(i+a)*y^(j+b)*(R-x-y)^k := by
    funext x y;unfold weight2;ring
  have hd : (i+a+(j+b)+k+2).factorial ∣ massDen N a b k :=
    Nat.factorial_dvd_factorial (by omega)
  rw [weightA,he,wedge_beta h,massCoeff,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_div hd (by positivity),show i+j+(a+b+k+2) = i+a+(j+b)+k+2 by omega]
  push_cast;ring

lemma mass_result {R : ℝ} (h : 0 ≤ R) {N : ℕ} (a b k : ℕ) (p : Table)
    (hn : p.length+width p ≤ N+1) :
    Z.val R (massArray N a b k p) = (massDen N a b k:ℝ) *
      wedge R (fun x y => weight2 R a b k x y*val x y p) :=
  ((linear_weight R a b k _).compute (mass_power h N a b k) p hn).symm

def radial (N a b k : ℕ) (p : Table) := RP.make (massArray N a b k p) (massDen N a b k)

theorem radial_eval {R : ℝ} (h : 0 ≤ R) {N : ℕ} (a b k : ℕ) (p : Table)
    (hn : p.length+width p ≤ N+1) :
    (radial N a b k p).ev R = wedge R (fun x y => weight2 R a b k x y*val x y p) := by
  have hd : 0 < massDen N a b k := Nat.factorial_pos _
  rw [radial,RP.make_val _ hd,mass_result h _ _ _ _ hn,mul_div_cancel_left₀ _ (by positivity)]

end Grid

end
end MaynardTaoAnalytic.Quartic

