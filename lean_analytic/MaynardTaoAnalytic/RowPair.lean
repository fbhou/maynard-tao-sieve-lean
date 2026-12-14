module

public import MaynardTaoAnalytic.TrialRows

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Marginal pairings and exact row energy. -/
open Set
variable {n : ℕ} {R S : ℝ} {F G : Vec (n+1) → ℝ} {g : Vec n → ℝ}

def marginal (F : Vec (n+1) → ℝ) (x : Vec n) := ∫ t,row F t x

lemma Fit.marg_eq (hf : Fit R F) (x : Vec n) :
    marginal F x = ∫ t in Icc (0:ℝ) R,Relative.row F t x :=
  zero_extend_int measurableSet_Icc (fun _ h => by rw [hf.row_off h])

lemma Fit.marg (hf : Fit R F) : Fit R (marginal F) := by
  have hb : BFn (marginal F) := by
    rw [funext hf.marg_eq]
    exact (hf.toBFn.rows (α:=Vec n × ℝ) measurable_snd measurable_fst).integrate
      (volume.restrict (Icc (0:ℝ) R))
  refine ⟨hb,fun x h => ?_⟩
  by_contra hx
  apply h
  rw [hf.marg_eq]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  exact not_ne_iff.mp (mt (((hf.row t).widen (sub_le_self R ht.1)).supp x) hx)

lemma line_last (F : Vec (n+1) → ℝ) (t : ℝ) (x : Vec n) :
    line (Fin.last n) F ((Fin.last n).insertNth t x) = marginal F x := by
  unfold line marginal row slice
  congr 1;ext u
  congr 1;ext j
  refine (Fin.last n).succAboveCases ?_ ?_ j
  · simp
  · intro i;rw [Function.update_of_ne ((Fin.last n).succAbove_ne i),Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]

lemma Fit.energy_last (hf : Fit R F) : energy (Fin.last n) F = mass (marginal F) := by
  let i := Fin.last n
  have h := slice_integrable i (hf.prod (hf.line_bdd i))
  rw [energy,slice_integral i (hf.prod (hf.line_bdd i)),integral_integral_swap h]
  unfold mass
  apply integral_congr_ae
  filter_upwards with x
  unfold i
  simp only [line_last,integral_mul_const]
  rw [sq];rfl

lemma dot_comm {n : ℕ} (f g : Vec n → ℝ) : dot f g = dot g f := by
  simp only [dot,mul_comm]

lemma dot_scale {n : ℕ} (f g : Vec n → ℝ) (c : ℝ) :
    dot (fun x => c*f x) g = c * dot f g := by simp only [dot,mul_assoc,integral_const_mul]

lemma Fit.dot_marg (hf : Fit R F) (hg : Fit S g) :
    dot (marginal F) g = ∫ t in Icc (0:ℝ) R,dot (Relative.row F t) g := by
  let s := scaledSimplex n S
  let μ := volume.restrict s
  have : IsFiniteMeasure μ := by
    unfold μ s;exact ⟨by simp [lt_top_iff_ne_top,scaled_finite]⟩
  have hi := ((hf.toBFn.rows (α:=Vec n × ℝ) measurable_snd measurable_fst).mul
    (hg.toBFn.comp measurable_fst)).int (μ.prod (volume.restrict (Icc (0:ℝ) R)))
  unfold dot
  have hu (u : Vec n → ℝ) : (∫ x,u x*g x) = ∫ x,u x*g x ∂μ :=
    zero_extend_int (scaledSimplex_measurableSet _ _) (fun x h => by
      rw [not_ne_iff.mp (mt (hg.supp x) h),mul_zero])
  simp_rw [hu,hf.marg_eq,← integral_mul_const]
  exact integral_integral_swap hi

lemma Fit.dot_int (hf : Fit R F) (hg : Fit S g) :
    BFn (fun t => dot (Relative.row F t) g) := by
  let s := scaledSimplex n S
  let μ := volume.restrict s
  have : IsFiniteMeasure μ := by
    unfold μ s;exact ⟨by simp [lt_top_iff_ne_top,scaled_finite]⟩
  have hu : (fun t => dot (Relative.row F t) g) =
      fun t => ∫ x,Relative.row F t x*g x ∂μ := by
    ext t
    exact zero_extend_int (scaledSimplex_measurableSet _ _) (fun x h => by
      rw [not_ne_iff.mp (mt (hg.supp x) h),mul_zero])
  rw [hu]
  exact ((hf.toBFn.rows (α:=ℝ × Vec n) measurable_fst measurable_snd).mul
    (hg.toBFn.comp measurable_snd)).integrate μ

end
end MaynardTaoAnalytic.Relative

