module

public import RootWeight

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

/-! A one-sided perturbation of a positive profile suffices. -/
variable {η R ε : ℝ} {U : Profile}

def debit (η R : ℝ) (U : Profile) :=
  (sieveConstant+7*η-score (η^2) R U)/2

lemma debit_nn (hu : Sectors (η^2) R U) (hs : size U = 1) (he : 0 < η) (he' : η ≤ 1) :
    0 ≤ debit η R U :=
  div_nonneg (sub_nonneg.mpr (pressure_unit hu he he' hs)) (by norm_num)

lemma vertex_variation (hu : Sectors (η^2) R U) (hs : size U = 1)
    (he : 0 < η) (he' : η ≤ 1) (hx : 0 < ε) (hx' : ε^2*(R+η^2) ≤ 1) :
    let Y := tilted (η^2) R U
    let p := prod U (remove U)
    let δ := debit η R U
    flow (η^2) R U ≤ 2*(prod Y (remove U)-p*prod Y U)
      +δ/ε+(p+δ)*ε*(R+η^2) := by
  intro Y p δ
  have hy := hu.tilt
  have hz := perturb hu hx'
  have hd := pressure hz he he'
  have hδ : 0 ≤ δ := debit_nn hu hs he he'
  have hp : 0 ≤ p := prod_nn hu hu.del
  have h₁ : sieveConstant-1-log (η^2)+R+7*η = 2*(p+δ) := by
    unfold p δ debit score;ring
  rw [h₁,size_along hy hu,hs,remove_along hy hu,prod_comm,prod_along hy.del hu.del hz,
    prod_comm (remove Y) (along _ _ _),prod_comm (remove U) (along _ _ _),prod_along hy hu hy.del,prod_along hy hu hu.del] at hd

  have h₂ := mul_nonneg (sq_nonneg ε) (prod_nn hy hy.del)
  have h₃ := mul_nonneg (mul_nonneg hδ hx.le) (prod_nn hy hu)
  have h₄ := mul_le_mul_of_nonneg_left (tilted_mass hu hs)
    (mul_nonneg (add_nonneg hp hδ) (sq_nonneg ε))
  apply (mul_le_mul_iff_right₀ hx).mp
  unfold flow
  unfold Y p at *
  linarith only [hd,h₂,h₃,h₄,mul_div_cancel₀ δ hx.ne']

end
end XorOpenProblems.Ladder
