module

public import ShortBound
public import LiftValue
public import BridgeThreshold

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

/-! Join two trials along a fixed cut. We use only the values on the
two open intervals, so no boundary condition is needed. -/
variable {n : ℕ} {B a : ℝ} {h : Vec (n+3) → ℝ} {F G : Vec (n+4) → ℝ}

def joinAt (b : ℝ) (F G : Vec (n+4) → ℝ) (X : Vec (n+4)) :=
  if X (Fin.last _) < b then F X else G X

lemma join_fit (b : ℝ) (hf : Fit 1 F) (hg : Fit 1 G) : Fit 1 (joinAt b F G) := by
  let A := {X : Vec (n+4) | X (Fin.last _) < b}
  have ha : MeasurableSet A := measurableSet_lt (measurable_pi_apply _) measurable_const
  have he : joinAt b F G = fun X => A.indicator F X + Aᶜ.indicator G X := by
    ext X
    by_cases hx : X (Fin.last _) < b <;> simp [A,joinAt,hx]
  refine ⟨by rw [he]; exact (hf.toBFn.cut ha).add (hg.toBFn.cut ha.compl),?_⟩
  intro X hx
  unfold joinAt at hx
  split at hx
  · exact hf.supp _ hx
  exact hg.supp _ hx

lemma join_value (s : Large B n) (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) (hg : Fit 1 G) :
    score m h (joinAt (Ky.width B n) F G) = front B m h F+back B m h G := by
  rw [both s m hh (join_fit _ hf hg)]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    apply congrArg (valueAt m h)
    ext X
    simp [row,slice,joinAt,ht.2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  apply congrArg (valueAt m h)
  ext X
  simp [row,slice,joinAt,ht.1.not_gt]

lemma back_relax (s : Large B n) (ha : 0 ≤ a) (hh : Fit 1 h) (hf : Fit 1 F) :
    back B (mid n+a) h F ≤ back B (mid n) h F := by
  have hi (m : ℝ) := (score_int m hh hf).mono_set
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc s.pos.le le_rfl))
  refine setIntegral_mono_on (hi _) (hi _) measurableSet_Ioo ?_
  intro t _
  unfold valueAt
  linarith only [mul_nonneg ha (mass_pos (row F t))]

lemma second_perp {v : Wave n} (hv : v.lost=gap (n+1)) : Perp v.raw := by
  refine ⟨v.good,v.norm,?_⟩
  have he : A_u (units _) (topVec n) = mid n • topVec n :=
    (Fhat_spec (units_pos (n+3))).2.2
  have hh : ⟪A_u (units _) v.vec,topVec n⟫=⟪v.vec,A_u (units _) (topVec n)⟫ :=
    A_u_isSymmetric _ _ _
  rw [v.eig,he,real_inner_smul_left,real_inner_smul_right] at hh
  rw [Wave.raw,vector_ext,←show v.vec=toL2 v.f from rfl]
  exact (mul_eq_zero.mp (show gap (n+1)*⟪v.vec,topVec n⟫=0 by
    rw [←hv,Wave.lost,sub_mul,hh,sub_self])).resolve_left (gap_pos _).ne'

lemma tested {v : Wave n} (hv : v.lost=gap (n+1)) (hf : Fit 1 F) :
    score (mid n) v.raw F ≤ 1/Bridge.critical (n+1) := by
  obtain ⟨hq,hq'⟩ := Bridge.at_threshold (n+1)
  have ho := (second_perp hv).orth
  rw [Wave.raw,vector_ext,real_inner_comm] at ho
  exact Bridge.dual_bound (units_pos (n+3)) hq hq' v.above.unit ho hf

end
end XorOpenProblems.Transition
