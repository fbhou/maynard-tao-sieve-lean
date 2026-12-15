module

public import RootSquare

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

/-! Integrate the fiber inequality. This uses the actual insertion
and deletion operators on the profile, with no weak limit. -/
variable {j : ℕ} {R η t y A r : ℝ} {U : Profile} {X : Vec j}

set_option maxHeartbeats 500000 in
lemma edge_sum (hu : Sectors (η^2) R U) (he : 0 < η) (hX : X ∈ scaledSimplex j R)
    (t : ℝ) :
    let Y := tilted (η^2) R U
    2*U j X*remove U j X-2*t*(Y j X*remove U j X-U j X*remove Y j X) ≤
      incoming R (U (j+1)) X+(U j X)^2*
        (∫ x in Icc (η^2) (spare (η^2) R X),dual (spare (η^2) R X) t x) := by
  intro Y
  let c := √(↑(j+1:ℕ):ℝ)
  let s := spare (η^2) R X
  let G := fun x => c*row (U (j+1)) x X
  let H := fun x => c*row (Y (j+1)) x X
  let u := U j X
  let v := Y j X
  let μ := volume.restrict (Icc (η^2) s)
  have hi : Integrable G μ := ((row_int (hu.level _).toFit X).const_mul c).integrableOn
  have hj : Integrable H μ := ((row_int (hu.tilt.level _).toFit X).const_mul c).integrableOn

  have hk : Integrable (fun x => (↑(j+1:ℕ):ℝ)*x*row (U (j+1)) x X^2) μ := by
    have hb : BFn (fun x => row (U (j+1)) x X) :=
      (hu.level _).toBFn.rows measurable_id measurable_const
    have hs : 0 ≤ s := (sq_nonneg _).trans (spare_range hX (η^2)).1
    have hL := ((small_bdd (by positivity : 0 ≤ s+η^2+1)).mul hb.sq).intervalInt (η^2) s
    refine ((hL.integrable.const_mul (↑(j+1:ℕ):ℝ))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [small,ite_eq_left (show x ∈ Ico 0 (s+η^2+1) from
      ⟨(sq_nonneg _).trans hx.1,by linarith [hx.2,sq_nonneg η]⟩),mul_assoc]
  have hd : Integrable (dual s t) μ := (dual_cont he s t).integrableOn_Icc
  have hab : Integrable (fun x => v*G x-u*H x) μ := (hi.const_mul v).sub (hj.const_mul u)
  have ha : Integrable (fun x => 2*u*G x-2*t*(v*G x-u*H x)) μ :=
    (hi.const_mul _).sub (hab.const_mul _)
  have hb : Integrable
      (fun x => (↑(j+1:ℕ):ℝ)*x*row (U (j+1)) x X^2+u^2*dual s t x) μ :=
    hk.add (hd.const_mul _)
  have hx := integral_mono_ae ha hb (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact single_price U (η^2) hX t x ((sq_nonneg _).trans hx.1) (hu.cutoff.trans_le hx.1))
  have hG : (∫ x,G x ∂μ) = remove U j X := by
    unfold μ G s
    rw [integral_const_mul,hard_integral hu,remove]
  have hH : (∫ x,H x ∂μ) = remove Y j X := by
    unfold μ H s Y
    rw [integral_const_mul,hard_integral hu.tilt,remove]
  rw [integral_sub (hi.const_mul _) (hab.const_mul _),integral_const_mul (2*u),hG,
    integral_const_mul (2*t),integral_sub (hi.const_mul _) (hj.const_mul _),
    integral_const_mul v,hG,integral_const_mul u,hH,integral_add hk (hd.const_mul _),
    integral_const_mul (u^2)] at hx
  exact hx.trans (add_le_add_left (row_charge (hu.level _).toFit hu.radius X (η^2) s) _)

end
end XorOpenProblems.Ladder
