module

public import LadderFillMass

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

/-! Exact marginal of the dressed vector, retaining the small loss
from integrating over all radii. -/
variable {n j k : ℕ} {a R η : ℝ} {U : Profile} {φ : ℝ → ℝ} {X : Vec j} {Z : Vec k}

def gain (a η : ℝ) (φ : ℝ → ℝ) := ∫ t in Ico 0 a,(1-t/η)*φ t

lemma gain_pos (hp : Seed a φ) (he : a ≤ η) (h : 0 < η) : 0 ≤ gain a η φ :=
  setIntegral_nonneg measurableSet_Ico (fun t ht => mul_nonneg
    (sub_nonneg.mpr ((div_le_one h).mpr (ht.2.le.trans he))) (hp.positive t ht))

lemma fade_test {F : Vec (n+1) → ℝ} (hf : Test R F) (ha : 0 ≤ a) (he : a ≤ η)
    (h : 0 < η) : Test R (fade a η F) := by
  refine ⟨(faded_fit hf.toFit ha η).marg,?_,?_⟩
  · intro x σ
    simp_rw [fade,marginal,faded_row,row_join hf.sym,hf.sym.extend]
  intro x
  refine integral_nonneg (fun t => ?_)
  rw [faded_row]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one h).mpr ((small_cap ha t).trans he))) (hf.pos _)

lemma fade_line (hu : Sectors a R U) (e : Layout j k n)
    (hx : X ∈ hard j a) (hz : Z ∈ soft k a) (η : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    row (faded a η (fill (n+1) a φ U)) t (pack e X Z) =
    ((Ico 0 a).indicator (fun x => (1-x/η)*φ x) t * (U j X / √((n+1).choose j:ℝ)) +
      row (U (j+1)) t X / √((n+1).choose (j+1):ℝ)) * mult φ Z := by
  rw [faded_row,row_join (fill_sym hu _ _),row_join (hu.level _).sym]
  by_cases ht : a ≤ t
  · have h0 : t ∉ Ico 0 a := fun h => ht.not_gt h.2
    rw [← add_left e,fill_pack hu _ (hard_join.mpr ⟨ht,hx⟩) hz,
      indicator_of_notMem h0,small,ite_eq_right h0]
    ring
  have hu' : U (j+1) (Rates.join t X) = 0 := not_ne_iff.mp
    (fun h => ht (hard_join.mp (hu.big _ _ h)).1)
  rw [hu']
  by_cases ht' : 0 ≤ t
  · have h0 : t ∈ Ico 0 a := ⟨ht',lt_of_not_ge ht⟩
    rw [← add_right e,fill_pack hu _ hx (soft_join.mpr ⟨h0,hz⟩),
      indicator_of_mem h0,mult_join,small,ite_eq_left h0]
    ring
  have h0 : t ∉ Ico 0 a := fun h => ht' h.1
  have hf : fill (n+1) a φ U (Rates.join t (pack e X Z)) = 0 := by
    by_contra h
    have hv := fill_nn hu.cutoff.le h 0
    exact ht' (by simpa only [Rates.join,Fin.insertNth_apply_same] using hv)
  rw [hf,indicator_of_notMem h0]
  ring

lemma gain_int (hp : Seed a φ) (η : ℝ) :
    Integrable ((Ico 0 a).indicator (fun x => (1-x/η)*φ x)) := by
  have hh : BFn (fun t => (1-small a t/η)*φ t) := by
    have hv : BFn (small a) := by
      by_cases ha : 0 ≤ a
      · exact small_bdd ha
      have h0 : small a = fun _ => 0 := by
        ext t;exact ite_eq_right (fun h => ha (h.1.trans h.2.le))
      rw [h0];exact BFn.const _
    simp only [div_eq_mul_inv]
    exact ((BFn.const _).sub (hv.mul (BFn.const _))).mul hp.good
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  refine (hh.on (by simp : volume (Ico 0 a) ≠ ⊤)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [small,ite_eq_left ht]

lemma row_int {F : Vec (n+1) → ℝ} (hf : Fit R F) (Y : Vec n) :
    Integrable (fun t => row F t Y) := by
  refine (hf.toBFn.rows measurable_id measurable_const).extInt
    measurableSet_Icc (isCompact_Icc (a:=0) (b:=R)).measure_lt_top.ne ?_
  intro t ht
  by_contra h
  exact ht (congrFun (hf.row_off h) Y)

lemma fade_pack (hu : Sectors a R U) (hp : Seed a φ) (e : Layout j k n)
    (hx : X ∈ hard j a) (hz : Z ∈ soft k a) (η : ℝ) :
    fade a η (fill (n+1) a φ U) (pack e X Z) =
    (gain a η φ * (U j X / √((n+1).choose j:ℝ)) +
      marginal (U (j+1)) X / √((n+1).choose (j+1):ℝ)) * mult φ Z := by
  unfold fade marginal
  simp_rw [fade_line hu e hx hz]
  rw [integral_mul_const,integral_add ((gain_int hp η).mul_const _)
    ((row_int (hu.level _).toFit X).div_const _),integral_mul_const,integral_div,
    integral_indicator measurableSet_Ico,gain]

end
end XorOpenProblems.Ladder
