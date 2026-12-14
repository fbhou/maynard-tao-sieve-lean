module

public import MaynardTaoAnalytic.RadialTrial

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Slicing raw forms in the final coordinate, including on enlarged
simplices. The estimates are pointwise in the slicing parameter. -/
open Set Finset
variable {n : ℕ} {R : ℝ} {F G : Vec (n+1) → ℝ}

def row (F : Vec (n+1) → ℝ) := slice (Fin.last n) F
def stack (g : ℝ → Vec n → ℝ) (x : Vec (n+1)) :=
  g (x (Fin.last n)) (fun i : Fin n => x i.castSucc)

lemma row_snoc (F : Vec (n+1) → ℝ) (t : ℝ) (x : Vec n) :
    row F t x = F (Fin.snoc x t) := by
  unfold row slice
  congr 1;ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i;simp

lemma row_stack (g : ℝ → Vec n → ℝ) (t : ℝ) : row (stack g) t = g t := by
  ext x;rw [row_snoc];simp [stack]

lemma stack_fit {g : ℝ → Vec n → ℝ} (hg : BFn (fun p : ℝ × Vec n => g p.1 p.2))
    (ht : ∀ t x,g t x ≠ 0 → 0 ≤ t ∧ x ∈ scaledSimplex n (R-t)) :
    Fit R (stack g) := by
  refine ⟨hg.comp (u:=fun x : Vec (n+1) => (x (Fin.last n),fun i : Fin n => x i.castSucc))
    (by fun_prop),fun x h => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht (x (Fin.last n)) (fun i => x i.castSucc) h
  constructor
  · intro i;exact Fin.lastCases h₁ h₂ i
  rw [Fin.sum_univ_castSucc]
  exact le_sub_iff_add_le.mp h₃

lemma BFn.rows {α : Type} [MeasurableSpace α] (hf : BFn F) {t : α → ℝ} {x : α → Vec n}
    (ht : Measurable t) (hx : Measurable x) : BFn (fun p => row F (t p) (x p)) :=
  hf.comp (((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.measurable).comp
    (ht.prodMk hx))

lemma Fit.row (hf : Fit R F) (t : ℝ) : Fit (R-t) (Relative.row F t) := by
  refine ⟨hf.toBFn.rows measurable_const measurable_id,fun x h => ?_⟩
  rw [row_snoc] at h
  have hp := hf.supp _ h
  have hs := hp.2
  rw [Fin.sum_univ_castSucc] at hs
  simp only [Fin.snoc_last,Fin.snoc_castSucc] at hs
  exact ⟨fun i => by simpa using hp.1 i.castSucc, le_sub_iff_add_le.mpr hs⟩

lemma Fit.row_off (hf : Fit R F) {t : ℝ} (ht : t ∉ Icc (0:ℝ) R) :
    Relative.row F t = fun _ => 0 := by
  ext x;rw [row_snoc]
  by_contra h
  have hx := hf.supp _ h
  have h₀ := hx.1 (Fin.last n)
  have h₁ := (single_le_sum (fun j _ => hx.1 j) (mem_univ (Fin.last n))).trans hx.2
  exact ht (by simpa using And.intro h₀ h₁)

lemma zero_extend_int {α : Type} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f : α → ℝ} (hs : MeasurableSet s) (h : ∀ x,x ∉ s → f x = 0) :
    (∫ x,f x ∂μ) = ∫ x in s,f x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx,h x]

lemma Fit.dot_rows (hf : Fit R F) (hg : BFn G) :
    dot F G = ∫ t in Icc (0:ℝ) R,dot (Relative.row F t) (Relative.row G t) := by
  rw [dot,slice_integral (Fin.last n) (hf.prod hg)]
  change (∫ t,dot (Relative.row F t) (Relative.row G t)) = _
  apply zero_extend_int measurableSet_Icc
  intro t ht;rw [hf.row_off ht];simp [dot]

lemma dot_self {k : ℕ} (f : Vec k → ℝ) : dot f f = mass f := by simp only [dot,mass,pow_two]

lemma Fit.mass_rows (hf : Fit R F) :
    mass F = ∫ t in Icc (0:ℝ) R,mass (Relative.row F t) := by
  simpa only [dot_self] using hf.dot_rows hf.toBFn

lemma Fit.energy_rows (hf : Fit R F) (i : Fin n) :
    energy i.castSucc F = ∫ t in Icc (0:ℝ) R,energy i (Relative.row F t) := by
  have he : i.castSucc = (Fin.last n).succAbove i := (congrFun Fin.succAbove_last i).symm
  rw [he,energy,slice_integral (Fin.last n) (hf.prod (hf.line_bdd _))]
  simp only [← line_insert]
  change (∫ t,energy i (Relative.row F t)) = _
  apply zero_extend_int measurableSet_Icc
  intro t ht;rw [hf.row_off ht];simp [energy]

lemma Fit.energy_int (hf : Fit R F) (i : Fin n) :
    Integrable (fun t => energy i (Relative.row F t)) := by
  simp only [Relative.row,energy,line_insert]
  exact (slice_integrable (Fin.last n) (hf.prod (hf.line_bdd ((Fin.last n).succAbove i)))).integral_prod_left

lemma Fit.q_rows (hf : Fit R F) (a : Fin n → ℝ) (B : ℝ) :
    qForm (Fin.snoc a B) F = (∫ t in Icc (0:ℝ) R,qForm a (Relative.row F t)) +
        B*energy (Fin.last n) F := by
  simp only [qForm,Fin.sum_univ_castSucc,Fin.snoc_last,Fin.snoc_castSucc,hf.energy_rows]
  rw [integral_finsetSum _ (fun i _ => (hf.energy_int i).integrableOn.const_mul _)]
  simp only [integral_const_mul]

end
end MaynardTaoAnalytic.Relative

