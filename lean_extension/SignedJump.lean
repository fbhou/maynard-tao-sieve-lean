module

public import SignedRow

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A one-step estimate for the absolute increments of a signed profile.
The two auxiliary functions are an accumulated majorant and a discounted
sum of its increments. They are only used at finitely many radii. -/
variable {n : ℕ} {R r : ℝ} {U V F G : Vec n → ℝ}

def J (x : ℝ) := x*|x|

def jump (F G : Vec n → ℝ) := ∫ y,|J (F y)-J (G y)|

lemma abs_bfn {α : Type} [MeasurableSpace α] {f : α → ℝ} (h : BFn f) :
    BFn (fun x => |f x|) := by
  obtain ⟨C,hC,hx⟩ := h.bounded
  refine ⟨by have := h.meas;fun_prop,C,hC,fun x => ?_⟩
  rw [abs_abs]
  exact hx x

lemma J_bound {x y u : ℝ} (hx : |x| ≤ u) :
    |J y - J x| ≤ (u+|y-x|)^2-u^2 := by
  have he : J y-J x = (y-x)*|y| + x*(|y|-|x|) := by unfold J;ring
  have hy : |y| ≤ u+|y-x| := by
    linarith only [abs_sub_abs_le_abs_sub y x,hx]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_abs]
  have h := mul_le_mul hx (abs_abs_sub_abs_le_abs_sub y x) (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith only [h,mul_le_mul_of_nonneg_left hy (abs_nonneg (y-x))]

lemma jump_bound (hf : Fit R F) (hg : Fit R G) (hu : Fit R U)
    (h : ∀ y,|F y| ≤ U y) :
    jump G F ≤ mass (U + fun y => |G y-F y|) - mass U := by
  have ht : Fit R (U + fun y => |G y-F y|) := fit_add hu (fit_abs (fit_sub hg hf))
  have hv : Integrable (fun y => |J (G y)-J (F y)|) := by
    refine (abs_bfn ((hg.toBFn.mul (abs_bfn hg.toBFn)).sub
      (hf.toBFn.mul (abs_bfn hf.toBFn)))).extInt
      (scaledSimplex_measurableSet n R) (scaled_finite n R) ?_
    intro y hy
    by_contra hx
    exact hy (by simp [not_ne_iff.mp (mt (hf.supp y) hx),not_ne_iff.mp (mt (hg.supp y) hx)])
  rw [jump,mass,mass,←integral_sub ht.square hu.square]
  exact integral_mono hv (ht.square.sub hu.square) fun y => J_bound (y:=G y) (h y)

lemma mass_pair (hu : Fit R U) (hv : Fit R V) :
    mass U ≤ 4*mass (U-V)+16*mass V := by
  have ht := fit_sub hu hv
  rw [mass,mass,mass,←integral_const_mul,←integral_const_mul,
    ←integral_add (ht.square.const_mul _) (hv.square.const_mul _)]
  refine integral_mono hu.square ((ht.square.const_mul _).add (hv.square.const_mul _)) ?_
  intro x
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (U x-2*V x)]

lemma update_scalar (hr : 0 ≤ r) (hr' : r ≤ 1) (x z : ℝ) :
    (1-r)*x^2 + 4*r*(x-r*z)^2 ≤ 4*(x-z)^2+16*(1-r^2)*z^2 := by
  have h : 0 ≤ 44+28*r-4*r^2 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (3*(x-z)-(4*r+1)*z)),
     mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') h) (sq_nonneg z)]

lemma update_mass (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : Fit R U) (hv : Fit R V) :
    (1-r)*mass U + 4*r*mass (U-r • V) ≤
      4*mass (U-V)+16*(1-r^2)*mass V := by
  have ha : Fit R (U-r • V) := fit_sub hu (hv.scale _)
  have hb := fit_sub hu hv
  rw [mass,mass,mass,mass,←integral_const_mul,←integral_const_mul,
      ←integral_const_mul,←integral_const_mul,
      ←integral_add (hu.square.const_mul _) (ha.square.const_mul _),
      ←integral_add (hb.square.const_mul _) (hv.square.const_mul _)]
  exact integral_mono ((hu.square.const_mul _).add (ha.square.const_mul _))
    ((hb.square.const_mul _).add (hv.square.const_mul _))
    fun x => update_scalar hr hr' (U x) (V x)

end
end XorOpenProblems.Signed
