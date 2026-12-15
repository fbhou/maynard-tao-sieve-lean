module

public import PinnedKernel

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The diagonal marginal term. Two independent values of the marked
position leave a domain cut at the maximum of the values. -/

variable {n : ℕ} {a s t : ℝ} {p : ℝ → ℝ}
variable (i : Fin (n+1)) (v : CSimplex n)

def row (x : ℝ × Vec n) := extSimplex (node i v) (i.insertNth x.1 x.2)
def gram (z : ℝ × ℝ) :=
   ∫ y in simplex n,row i v (z.1,y) * row i v (z.2,y)

lemma row_bdd : BFn (row i v) :=
  (ext_fit (node i v)).toBFn.comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measurable

lemma gram_bdd : BFn (gram i v) := by
  have : IsFiniteMeasure (volume.restrict (simplex n)) :=
    isFiniteMeasure_restrict.mpr (volume_simplex_lt_top n).ne
  have h : BFn (fun x : (ℝ × ℝ) × Vec n => row i v (x.1.1,x.2)*row i v (x.1.2,x.2)) :=
    ((row_bdd i v).comp (measurable_fst.fst.prodMk measurable_snd)).mul
    ((row_bdd i v).comp (measurable_fst.snd.prodMk measurable_snd))
  exact h.integrate _

lemma row_zero {y : Vec n} (hy : y ∉ simplex n) (t : ℝ) : row i v (t,y) = 0 :=
  extSimplex_of_notMem _ (fun h => hy ((mem_simplex_insertNth _ _ _).mp h).1)

lemma row_eval {y : Vec n} (ht : 0 ≤ t) :
    row i v (t,y) = (scaledSimplex n (1-t)).indicator (extSimplex v) y := by
  have hm : i.insertNth t y ∈ simplex (n+1) ↔ y ∈ scaledSimplex n (1-t) := by
    rw [mem_simplex_insertNth]
    constructor
    · rintro ⟨h,_,h'⟩
      exact ⟨h.1,by linarith⟩
    exact fun h => ⟨⟨h.1,by linarith [h.2]⟩,ht,by linarith [h.2]⟩
  unfold row
  by_cases h : y ∈ scaledSimplex n (1-t)
  · rw [node_row i v _ (hm.mpr h),indicator_of_mem h]
    simp only [Fin.insertNth_apply_succAbove]
  rw [extSimplex_of_notMem _ (mt hm.mp h),indicator_of_notMem h]

lemma gram_eq (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gram i v (s,t) = ∫ y in scaledSimplex n (1-max s t),extSimplex v y^2 := by
  unfold gram
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [row_zero i v hy,zero_mul]),←integral_indicator
    (scaledSimplex_measurableSet _ _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [row_eval i v hs,row_eval i v ht]
  rcases le_total s t with h|h
  · rw [max_eq_right h]
    by_cases hy : y ∈ scaledSimplex n (1-t)
    · have hx := scaled_le n (sub_le_sub_left h 1) hy
      rw [indicator_of_mem hy,indicator_of_mem hx,indicator_of_mem hy,sq]
    rw [indicator_of_notMem hy,mul_zero,indicator_of_notMem hy]
  rw [max_eq_left h]
  by_cases hy : y ∈ scaledSimplex n (1-s)
  · have hx := scaled_le n (sub_le_sub_left h 1) hy
    rw [indicator_of_mem hy,indicator_of_mem hx,indicator_of_mem hy,sq]
  rw [indicator_of_notMem hy,zero_mul,indicator_of_notMem hy]

def diagCost (v : CSimplex n) := (0+‖v‖^2 * n)*vol n
lemma diagCost_nonneg (v : CSimplex n) : 0 ≤ diagCost v := by
  have h := vol_pos n
  unfold diagCost
  positivity

lemma gram_kernel (ha : a ≤ 1/4) : Kernel a (diagCost v) (gram i v) := by
  have h0 := diagCost_nonneg v
  have he (s : ℝ) (hs : s ∈ Icc 0 a) (t : ℝ) (ht : t ∈ Icc 0 a) :
      |gram i v (s,t) - gram i v (0,t)| ≤ diagCost v*s := by
    rw [gram_eq i v hs.1 ht.1,gram_eq i v le_rfl ht.1,max_eq_right ht.1]
    have hm : max s t ≤ a := max_le hs.2 ht.2
    apply moving (ext_fit v).toBFn.sq (ext_fit v).toBFn.sq
      (by linarith) (sub_le_sub_left (le_max_right _ _) _) (sub_le_self _ ht.1)
      (sq_nonneg ‖v‖) (le_refl 0)
    · have h : max s t ≤ s+t := max_le (by linarith [ht.1]) (by linarith [hs.1])
      linarith
    · intro y
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((extSimplex_abs_le _ _).trans (le_abs_self _))
    exact fun _ _ => by simp
  refine ⟨gram_bdd i v,h0,he,fun s hs t ht => ?_⟩
  have h := he t ht s hs
  rw [gram_eq i v ht.1 hs.1,gram_eq i v le_rfl hs.1,max_comm t s,max_comm 0 s] at h
  rwa [gram_eq i v hs.1 ht.1,gram_eq i v hs.1 le_rfl]

lemma square_swap {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {F : X × Y → ℝ} (h : BFn F) :
    (∫ y, (∫ x,F (x,y) ∂μ)^2 ∂ν) =
      ∫ x,∫ z,∫ y, F (x,y)*F (z,y) ∂ν ∂μ ∂μ := by
  have hb : BFn (fun y => ∫ x, F (x,y) ∂μ) :=
    (h.comp (measurable_snd.prodMk measurable_fst)).integrate μ
  have hu : BFn (fun v : Y × X => F (v.2,v.1)*(∫ z,F (z,v.1) ∂μ)) :=
    (h.comp (measurable_snd.prodMk measurable_fst)).mul (hb.comp measurable_fst)
  simp_rw [sq,← integral_mul_const]
  rw [integral_integral_swap (hu.int (ν.prod μ))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hw : BFn (fun v : Y × X => F (x,v.1)*F (v.2,v.1)) :=
    (h.comp (measurable_const.prodMk measurable_fst)).mul
      (h.comp (measurable_snd.prodMk measurable_fst))
  dsimp only
  simp_rw [←integral_const_mul]
  exact integral_integral_swap (hw.int (ν.prod μ))

lemma wave_diag (hp : Local a p) :
    J_func i (wave i v hp.toBFn) = edge a p p (gram i v) := by
  let μ := volume.restrict (Icc (0:ℝ) a)
  let ν := volume.restrict (simplex n)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (volume_simplex_lt_top n).ne
  have he : J_func i (wave i v hp.toBFn) = ∫ y, (T_op i (atom i v p) y)^2 := by
    exact integral_congr_ae ((T_congr i (wave_ae i v hp.toBFn)).pow_const 2)
  have hz (y : Vec n) :
      T_op i (atom i v p) y = ∫ t,p t*row i v (t,y) ∂μ := by
    rw [T_op,(atom_fit i v hp.toBFn).trial.extended]
    simp only [atom,Fin.insertNth_apply_same]
    exact hp.allInt _
  have hv : BFn (fun z : ℝ × Vec n => p z.1 * row i v z) :=
    (hp.toBFn.comp measurable_fst).mul (row_bdd i v)
  rw [he,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=simplex n)
       (fun y hy => by rw [hz];simp [row_zero i v hy])]
  simp_rw [hz]
  refine (square_swap (μ:=μ) (ν:=ν) hv).trans ?_
  have hg (x z : ℝ) :
      (∫ y,(p x*row i v (x,y))*(p z*row i v (z,y)) ∂ν) =
        p x * (p z*gram i v (x,z)) := by
    unfold gram
    rw [←integral_const_mul,←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    ring
  simp_rw [hg,integral_const_mul]
  rfl

end
end XorOpenProblems.Count

