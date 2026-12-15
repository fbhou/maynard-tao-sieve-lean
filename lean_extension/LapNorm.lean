module

public import LapLog

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Normalization by the exponential series. -/
variable {a z : ℝ}

lemma zero_identity (ha : 0 < a) (hz : 0 < z) :
    mu a z 0 + z*mu a z 1 = fall z a/a := by
  let f := fun x => -fall z x/x
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hz)
    exact h.neg.div_atTop tendsto_id
  let g := fun x : ℝ => atom a z x*x^0 + z*(atom a z x*x^1)
  have hi : Integrable g := (atom_int ha hz 0).add ((atom_int ha hz 1).const_mul z)
  have hd (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt f (g x) x := by
    have hp := ha.trans (show a < x from hx)
    unfold f g atom fall
    rw [cell_at hx]
    convert (((hasDerivAt_id' x).const_mul z).neg.exp.neg.div (hasDerivAt_id' x) hp.ne') using 1
    simp only [Pi.neg_apply]
    field_simp
    ring

  have hc : ContinuousWithinAt f (Ici a) a :=
    ((fall_cont z).continuousAt.neg.div continuousAt_id ha.ne').continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi.integrableOn ht
  rw [←zero_extend_int measurableSet_Ioi (f:=g) (by
    intro x hx
    simp [g,atom_off z (le_of_not_gt hx)])] at h
  unfold g f at h
  rw [integral_add (atom_int ha hz 0) ((atom_int ha hz 1).const_mul z),
    integral_const_mul] at h
  rw [neg_div,sub_neg_eq_add,zero_add] at h
  exact h

def normalizer (a z : ℝ) := exp (mu a z 0 - 1/a + z*offset a)

lemma normalizer_limit (hz : 0 < z) :
    Tendsto (fun a => normalizer a z) (𝓝[>] 0) (𝓝 (exp (z*log z))) := by
  have h := (((exp_slope z).sub ((total_log hz).const_mul z)).add_const
    (z*(1-eulerMascheroniConstant))).rexp
  rw [show -z-z*(-eulerMascheroniConstant-log z)+z*(1-eulerMascheroniConstant) =
    z*log z by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have he := zero_identity hp hz
  rw [normalizer,logTerm,offset]
  congr 1
  rw [fall] at he
  linarith only [he,sub_div (exp (-(z*x))) 1 x]

end
end XorOpenProblems.Laplace
