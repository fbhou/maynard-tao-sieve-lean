module

public import RootFiber

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum in a sector. The incoming cost has exactly the coefficient
needed for cancellation against the next sector. -/
variable {R η t y A r : ℝ} {U : Profile}

lemma edge_balance (hu : Sectors (η^2) R U) (he : 0 < η) (p : Support t y A r)
    (j : ℕ) (X : Vec j) :
    let Y := tilted (η^2) R U
    2*(U j X*remove U j X)-2*t*(Y j X*remove U j X-U j X*remove Y j X) +
      A*((Y j X)^2-2*r*(Y j X*U j X)+r^2*(U j X)^2) + spent (R+1) X*(U j X)^2 ≤
    (R+η^2+topPrice η t y A r)*(U j X)^2 + incoming R (U (j+1)) X := by
  intro Y
  by_cases hx : U j X = 0
  · have hv : Y j X = 0 := by simp [Y,tilted,hx]
    simp only [hx,hv,zero_pow two_ne_zero,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
    exact incoming_nn (U (j+1)) R X
  have hf := (hu.level j).supp X hx
  have hh := edge_sum hu he hf t
  dsimp only at hh
  have hd := mul_le_mul_of_nonneg_left
    (dual_bound p he (spare_range hf (η^2)).1) (sq_nonneg (U j X))
  have hv : Y j X = √(spare (η^2) R X)*U j X := by rw [show Y=tilted (η^2) R U from rfl,tilted,value_eq _ hf]
  rw [spent_full hf,hv]
  rw [show tilted (η^2) R U j X = _ from hv] at hh
  unfold spare at hd hh ⊢
  linarith only [hd,hh]

set_option maxHeartbeats 500000 in
lemma sector_balance (hu : Sectors (η^2) R U) (he : 0 < η) (p : Support t y A r) (j : ℕ) :
    let Y := tilted (η^2) R U
    2*dot (U j) (remove U j)-2*t*(dot (Y j) (remove U j)-dot (U j) (remove Y j)) +
      A*(mass (Y j)-2*r*dot (Y j) (U j)+r^2*mass (U j)) + paid (R+1) (U j) ≤
    (R+η^2+topPrice η t y A r)*mass (U j) + paid (R+1) (U (j+1)) := by
  intro Y
  have h₁ := (hu.level j).toFit
  have h₂ : Fit R (Y j) := (hu.tilt.level j).toFit
  have h₃ := (hu.del.level j).toFit
  have h₄ : Fit R (remove Y j) := (hu.tilt.del.level j).toFit
  have hib : Integrable (fun X => Y j X*remove U j X-U j X*remove Y j X) :=
    (h₂.prod h₃.toBFn).sub (h₁.prod h₄.toBFn)
  have hic : Integrable (fun X => (Y j X)^2-2*r*(Y j X*U j X)) :=
    h₂.square.sub ((h₂.prod h₁.toBFn).const_mul _)
  have hid : Integrable (fun X => (Y j X)^2-2*r*(Y j X*U j X)+r^2*(U j X)^2) :=
    hic.add (h₁.square.const_mul _)
  have hie : Integrable (fun X => 2*(U j X*remove U j X)-
      2*t*(Y j X*remove U j X-U j X*remove Y j X)) :=
    ((h₁.prod h₃.toBFn).const_mul _).sub (hib.const_mul _)
  have hif : Integrable (fun X => 2*(U j X*remove U j X)-
      2*t*(Y j X*remove U j X-U j X*remove Y j X)+
      A*((Y j X)^2-2*r*(Y j X*U j X)+r^2*(U j X)^2)) :=
    hie.add (hid.const_mul _)
  have hig := paid_integrable h₁ (show 0 ≤ R+1 by linarith only [hu.radius])
  have hih := incoming_int (hu.level (j+1)).toFit hu.radius
  rw [←incoming_eq (hu.level (j+1)) hu.radius]
  unfold dot mass paid
  rw [←integral_const_mul 2,←integral_sub (h₂.prod h₃.toBFn) (h₁.prod h₄.toBFn),
    ←integral_const_mul (2*t),←integral_sub ((h₁.prod h₃.toBFn).const_mul _) (hib.const_mul _),
    ←integral_const_mul (2*r),←integral_sub h₂.square ((h₂.prod h₁.toBFn).const_mul _),
    ←integral_const_mul (r^2),←integral_add hic (h₁.square.const_mul _),
    ←integral_const_mul A,←integral_add hie (hid.const_mul _),←integral_add hif hig,
    ←integral_const_mul (R+η^2+topPrice η t y A r),←integral_add (h₁.square.const_mul _) hih]
  exact integral_mono (hif.add hig) ((h₁.square.const_mul _).add hih) (edge_balance hu he p j)

end
end XorOpenProblems.Ladder
