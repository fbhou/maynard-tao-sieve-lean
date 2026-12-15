module

public import KyTwin

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate out all but the two marked positions before changing
variables. -/
variable {n : ℕ} {B : ℝ} {G : Vec (n+4) → ℝ}

def sliced (B : ℝ) (u : Wave n) (G : Vec (n+4) → ℝ) (x y : ℝ) :=
  ∫ Z,seed B u (twin x y Z)*G (twin x y Z)

def Located (B : ℝ) (G : Vec (n+4) → ℝ) :=
  ∀ x y Z,win B n y = 0 → G (twin x y Z) = 0

lemma swapped_located (B : ℝ) (v : Wave n) : Located B (place B v (penult n)) := by
  intro x y Z h
  rw [swapped_two,h,zero_mul]

lemma adjusted_located (B : ℝ) (u v : Wave n) : Located B (adjust u (place B v (penult n))) := by
  intro x y Z h
  rw [adjust,swapped_two,line_two]
  simp only [h,zero_mul,mul_zero,integral_zero,sub_zero]

lemma sliced_support (s : Large B n) (u : Wave n) (hs : Located B G)
    (x y : ℝ) (h : sliced B u G x y ≠ 0) :
    x ∈ Icc 0 (width B n/2) ∧ y ∈ Icc 0 (width B n/2) := by
  constructor
  · refine win_support s (fun hx => h ?_)
    simp only [sliced,seed_two,hx,zero_mul,integral_zero]
  refine win_support s (fun hy => h ?_)
  simp only [sliced,fun Z => hs x y Z hy,mul_zero,integral_zero]

lemma twin_meas {j : ℕ} : Measurable
    (fun p : (ℝ × ℝ) × Vec j => twin p.1.1 p.1.2 p.2) := by
  have h (k : ℕ) : Measurable (fun p : ℝ × Vec k => putEnd p.1 p.2) :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm.measurable
  exact (h (j+1)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((h j).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

lemma sliced_bdd (s : Large B n) (u : Wave n) (hg : BFn G) :
    BFn (fun p : ℝ × ℝ => sliced B u G p.1 p.2) := by
  have he (x y : ℝ) : sliced B u G x y =
      ∫ Z,seed B u (twin x y Z)*G (twin x y Z) ∂μSimplex (n+2) :=
    dot_simplex (((seed_fit s u).row_unit x).row_unit y) (fun Z => G (twin x y Z))
  simp_rw [he]
  exact (((seed_fit s u).toBFn.mul hg).comp (twin_meas (j:=n+2))).integrate (μSimplex (n+2))

lemma twin_integral (s : Large B n) (u : Wave n) (hg : BFn G) (hs : Located B G) :
    dot (seed B u) G = squareInt (width B n)
      (fun x y => jac x y * sliced B u G (ins x y) (ins y x)) := by
  rw [←change_square s.pos.le s.short (sliced_bdd s u hg) (sliced_support s u hs),
    seed_pair_int s u hg,squareInt]
  apply integral_congr_ae
  filter_upwards with x
  have hr : BFn (row G x) := hg.rows measurable_const measurable_id
  have hi := ((seed_fit s u).row_unit x).prod hr
  rw [dot,slice_integral (Fin.last _) hi]
  change (∫ y,sliced B u G x y) = _
  refine zero_extend_int measurableSet_Icc fun y h => ?_
  exact not_ne_iff.mp fun hv => h ⟨(sliced_support s u hs x y hv).2.1,
    (sliced_support s u hs x y hv).2.2.trans (by linarith only [s.pos])⟩

end
end XorOpenProblems.Ky
