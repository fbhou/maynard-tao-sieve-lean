module

public import ShortDual

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Scale the old operator to the support of a row. The projection
is on the unnormalized dilation, whose squared norm is R^d. -/
variable {n : ℕ} {f h : Vec (n+3) → ℝ} {R : ℝ}

def topVec (n : ℕ) := Fhat (units_pos (n+3))

lemma dilate_pair (hr : 0 < R) (f h : Vec (n+3) → ℝ) :
    dot f (Bridge.inward R h) = R^(n+3)*dot (rescaled R f) h := by
  rw [dot,scale_integral hr,dot]
  simp only [Bridge.inward,inv_smul_smul₀ hr.ne',rescaled]

lemma dilate_price (hr : 0 < R) (hf : Fit R f) (u : Wave n)
    (hu : u.vec=topVec n) :
    let P := R^(n+3)
    let v := Bridge.inward R u.raw
    P*qForm (units (n+3)) f ≤
      P*(R*(mid n-gap (n+1))*mass f)+R*gap (n+1)*dot f v^2 := by
  let k := rescaled R f
  have hk : Fit 1 k := by simpa only [div_self hr.ne'] using rescaled_fit hf hr
  have he : Bridge.inward R k = f := by
    ext X
    rw [Bridge.inward,show k=rescaled R f from rfl,rescaled,smul_inv_smul₀ hr.ne']
  have hv : dot k u.raw=⟪hk.trial.lift,topVec n⟫ := by
    rw [←hu]
    exact Marked.dot_lift hk.trial u.f
  have hq : qForm (units (n+3)) k ≤ (mid n-gap (n+1))*mass k + gap (n+1)*dot k u.raw^2 := by
    have h := Marked.loss_perp (units_pos (n+3)) hk.trial.lift
    rw [Marked.raw_form hk.trial,Marked.mass_lift hk.trial,hv]
    change gap (n+1)*(‖hk.trial.lift‖^2-⟪hk.trial.lift,topVec n⟫^2) ≤
      mid n*‖hk.trial.lift‖^2-⟪hk.trial.lift,A_u (units _) hk.trial.lift⟫ at h
    linarith only [h]
  have h₁ : mass f=R^(n+3)*mass k := rescaled_mass hr f
  have h₂ : qForm (units (n+3)) f = R^(n+3)*(R*qForm (units (n+3)) k) := by
    simpa only [he] using Bridge.inward_form k hr (units (n+3))
  have h₃ : dot f (Bridge.inward R u.raw) = R^(n+3)*dot k u.raw := dilate_pair hr _ _
  dsimp only
  rw [h₁,h₂,h₃]
  linarith only [mul_le_mul_of_nonneg_left hq
    (mul_nonneg (sq_nonneg (R^(n+3))) hr.le)]

lemma row_cost (hr : 0 < R) (hr' : R < 1) (hf : Fit R f) (hh : Fit 1 h)
    (u : Wave n) (hu : u.vec=topVec n) (a : ℝ) :
    let F := vector f
    let H := vector h
    let v := vector (Bridge.inward R u.raw)
    let P := R^(n+3)
    P*valueAt (mid n+a) h f ≤
      P*(2*⟪F,H⟫-(a+mid n*(1-R)+R*gap (n+1))*‖F‖^2)+R*gap (n+1)*⟪F,v⟫^2 := by
  have hi := hf.widen hr'.le
  have hv := (Bridge.inward_fit u.good hr).widen hr'.le
  dsimp only
  rw [valueAt,vector_dot hi hh,vector_dot hi hv,vector_mass hi]
  linarith only [dilate_price hr hf u hu]

lemma top_leak (hr : 0 < R) (hr' : R < 1) (u : Wave n) (hu : u.vec=topVec n)
    (h : L2Simplex (n+3)) (hh : ‖h‖=1) (ho : ⟪h,topVec n⟫=0) :
    ⟪h,vector (Bridge.inward R u.raw)⟫^2 ≤ 516*dim n*(1-R) := by
  let w := Bridge.shrink hr hr'.le u.f
  have he : vector (Bridge.inward R u.raw) = w := vector_eq
    ((Bridge.inward_fit u.good hr).widen hr'.le)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h (w-u.vec)) 2
  rw [sq_abs,hh,one_mul,inner_sub_right,hu,ho,sub_zero] at h₁
  rw [he]
  rw [←hu] at h₁
  exact h₁.trans (Signed.all_dilations u.above hr hr')

end
end XorOpenProblems.Transition
