module

public import MaynardTaoAnalytic.LowCompletion

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating the completed square on all fibers, including
the part of a short interval outside the simplex. -/
open Set
variable {n : ℕ} {N T k : ℝ} {F : Vec (n+1) → ℝ}

def low (i : Fin n) (N T d : ℝ) (x : Vec n) :=
  if x i ≤ d then weight N T (x i) else 0

def residue (i : Fin (n+1)) (N T d : ℝ) (F : Vec (n+1) → ℝ) :=
  ∫ y : Vec n, ∫ x in Icc (0:ℝ) d, (F (i.insertNth x y) - T_op i F y/weight N T x)^2

lemma Trial.int {F : Vec n → ℝ} (hf : Trial F) : Integrable F volume := by
  rw [← hf.extended,onSimplex,integrable_indicator_iff (simplex_measurableSet n)]
  exact hf.mem.integrable one_le_two

lemma Trial.low_int {F : Vec n → ℝ} (hf : Trial F) (hn : 0 < N) (ht : 0 < T)
    (i : Fin n) (d : ℝ) : Integrable (fun x => low i N T d x * F x^2) volume := by
  have hm : Measurable (low i N T d) := by
    unfold low weight
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      (by fun_prop) measurable_const
  refine (hf.sq.const_mul (weight N T 1)).mono' (hm.aestronglyMeasurable.mul
    hf.sq.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  by_cases hz : F x = 0
  · simp [hz]
  have hx := simplex_subset_unitCube _ (hf.supp x hz) i trivial
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (F x))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold low;split
  · rw [abs_of_pos (weight_pos hn ht hx.1)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx.2 ht.le) _
  · rw [abs_zero]; exact (weight_pos hn ht zero_le_one).le

lemma Trial.low_slice (hf : Trial F) (i : Fin (n+1)) (N T d : ℝ) (y : Vec n) :
    (∫ s in Icc (0:ℝ) d, weight N T s * F (i.insertNth s y)^2) =
    ∫ s : ℝ,low i N T d (i.insertNth s y)*F (i.insertNth s y)^2 := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1;ext s
  rw [low,Fin.insertNth_apply_same]
  by_cases hs : 0 ≤ s
  · by_cases h : s ≤ d <;> simp [h,hs]
  · have hz : F (i.insertNth s y) = 0 := by
      by_contra he
      exact hs ((mem_simplex_insertNth _ _ _).mp (hf.supp _ he)).2.1
    simp [hz,hs]

lemma Trial.above_slice (hf : Trial F) (i : Fin (n+1)) (d : ℝ) (y : Vec n) :
    (∫ s in Ioi d, F (i.insertNth s y)) = T_op i (above i d F) y := by
  rw [T_op,(above_good hf d i).extended,← integral_indicator measurableSet_Ioi]
  congr 1;ext s
  simp only [above,indicator,mem_Ioi,Set.mem_ofPred_eq,Fin.insertNth_apply_same]

lemma fiber_estimate (hf : Trial F) (hn : 0 < N) (ht : 0 < T) (hk : 0 < k)
    (hl : log (1+k)/T < 1) (i : Fin (n+1)) :
    let d := k/(N*T)
    energy i F + 1/N*residue i N T d F ≤
      (∫ x, low i N T d x * F x^2) + energy i (above i d F)/(1-log (1+k)/T) := by
  intro d
  have hi := hf.low_int hn ht i d
  let a := 1-log (1+k)/T
  let L (y : Vec n) := ∫ s : ℝ, low i N T d (i.insertNth s y)*F (i.insertNth s y)^2
  have hL : Integrable L volume := by
    have hsw := (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hi)
    exact hsw.integral_prod_left
  have h₁ := hf.J_int i
  have h₂ := (above_good hf d i).J_int i
  have h₃ : Integrable (fun y => L y + (T_op i (above i d F) y)^2/a) volume :=
    hL.add (h₂.div_const a)
  have h₄ := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hf.int)
  have h₅ := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hf.sq)
  have he : (∫ x, low i N T d x * F x^2) = ∫ y,L y := by
    rw [slice_integral i hi]
    exact integral_integral_swap (slice_integrable i hi)
  rw [hf.energy_J,(above_good hf d i).energy_J,he,add_comm,← le_sub_iff_add_le,
    J_func,J_func,residue,← integral_div,← integral_add hL (h₂.div_const _),
    ← integral_sub h₃ h₁,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (h₃.sub h₁) ?_
  filter_upwards [h₄.prod_right_ae,h₅.prod_right_ae] with y hy hy'
  have hz (s : ℝ) (hs : s < 0) : F (i.insertNth s y) = 0 := by
    by_contra he
    exact (not_le.mpr hs) ((mem_simplex_insertNth _ _ _).mp (hf.supp _ he)).2.1
  have h := low_completion hn ht hk hl (f:=fun s => F (i.insertNth s y)) hy hy' hz
  dsimp only at h
  rw [hf.low_slice,hf.above_slice] at h
  rw [T_op,hf.extended]
  exact le_sub_iff_add_le.mpr (by rw [add_comm];exact h)

end
end MaynardTaoAnalytic.Empirical
