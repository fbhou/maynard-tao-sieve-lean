module

public import MaynardTaoAnalytic.RegularTrials

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Repeated marginalization of a bounded Borel trial. -/
open Set
variable {n : ℕ} {F : Vec (n+1) → ℝ} {d : ℝ}

def V (d : ℝ) (F : Vec (n+1) → ℝ) (x : Vec n) := trunc 0 d F x
def marginal (F : Vec (n+1) → ℝ) (x : Vec n) := T_op 0 F x

lemma V_integral (d : ℝ) (F : Vec (n+1) → ℝ) (x : Vec n) :
    V d F x = ∫ s in Icc (0:ℝ) d,F (join s x) := rfl

lemma join_meas : Measurable (fun p : ℝ × Vec n => join p.1 p.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.measurable

lemma Regular.v_good (hf : Regular F) (d : ℝ) : Regular (Rates.V d F) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  constructor
  · exact (hf.meas.comp (join_meas.comp measurable_swap)).stronglyMeasurable.integral_prod_right'.measurable
  · intro x hx
    by_contra he
    apply hx
    rw [V_integral]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
    by_contra hz
    exact he ((mem_simplex_insertNth _ _ _).mp (hf.supp _ hz)).1
  · intro x;exact integral_nonneg fun _ => hf.pos _
  · refine ⟨B * volume.real (Icc (0:ℝ) d),by positivity,fun x => ?_⟩
    rw [V_integral]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      fun s _ => by rw [Real.norm_of_nonneg (hf.pos _)]; exact h _

lemma Sym.V (hf : Sym F) (d : ℝ) : Sym (Rates.V d F) := by
  intro x σ
  simp_rw [V_integral,hf.extend]

lemma Regular.marginal_eq (hf : Regular F) : marginal F = V 1 F := by
  ext x
  rw [marginal,T_op,hf.trial.extended,V_integral,← integral_indicator measurableSet_Icc]
  congr 1;ext t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem ht]
  rw [indicator_of_notMem ht]
  by_contra hn
  have h := simplex_subset_unitCube _ (hf.supp _ hn) 0 trivial
  rw [Fin.insertNth_apply_same] at h;exact ht h

lemma Regular.marginal_good (hf : Regular F) : Regular (Rates.marginal F) := by
  rw [hf.marginal_eq];exact hf.v_good _

lemma V_scale (d a : ℝ) (F : Vec (n+1) → ℝ) :
    V d (fun x => a * F x) = fun x => a * V d F x := by
  ext;simp only [V_integral,integral_const_mul]

lemma marginal_scale (a : ℝ) (F : Vec (n+1) → ℝ) :
    marginal (fun x => a * F x) = fun x => a * marginal F x := by
  ext y
  have he : onSimplex (n+1) (fun x => a * F x) = fun x => a * onSimplex (n+1) F x := by
    ext x;by_cases h : x ∈ simplex _ <;> simp [onSimplex,h]
  rw [marginal,T_op,he,integral_const_mul];rfl

lemma Regular.double {F : Vec (n+2) → ℝ} (hf : Regular F) (x : Vec n) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => F (join p.1 (join p.2 x)))
      ((volume.restrict (Icc (0:ℝ) a)).prod (volume.restrict (Icc (0:ℝ) b))) := by
  rw [Measure.prod_restrict]
  apply hf.int_on (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  exact join_meas.comp (measurable_fst.prodMk
    (join_meas.comp (measurable_snd.prodMk measurable_const)))

lemma Regular.V_marginal {F : Vec (n+2) → ℝ} (hf : Regular F) (hF : Sym F) (d : ℝ) :
    Rates.V d (Rates.marginal F) = Rates.marginal (Rates.V d F) := by
  rw [hf.marginal_eq,(hf.v_good d).marginal_eq]
  ext x
  simp only [V_integral]
  conv_lhs => enter [2,s,2,t];rw [hF.two]
  exact integral_integral_swap (hf.double x d 1)

lemma Regular.line_full (hf : Regular F) (i : Fin (n+1)) (x : Vec (n+1)) :
    line i F x = ∫ s in Icc (0:ℝ) 1, F (Function.update x i s) := by
  rw [line,← integral_indicator measurableSet_Icc]
  congr 1;ext t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem ht]
  rw [indicator_of_notMem ht]
  by_contra h
  have he := simplex_subset_unitCube _ (hf.supp _ h) i trivial
  rw [Function.update_self] at he;exact ht he

lemma Regular.line_swap (hf : Regular F) (i : Fin n) (x : Vec n) (d : ℝ) :
    (∫ s in Icc (0:ℝ) d,line i.succ F (join s x)) = line i (Rates.V d F) x := by
  have hi : Integrable (fun p : ℝ × ℝ => F (join p.1 (Function.update x i p.2)))
      ((volume.restrict (Icc (0:ℝ) d)).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    apply hf.int_on (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    refine join_meas.comp (f:=fun p : ℝ × ℝ => (p.1,Function.update x i p.2)) ?_
    exact measurable_fst.prodMk (Measurable.of_eval (fun j => by
      by_cases h : j = i
      · subst j;simp only [Function.update_self];exact measurable_snd
      · simp only [Function.update_of_ne h];exact measurable_const))
  have he (G : Vec n → ℝ) (hg : Regular G) :
      line i G x = ∫ t in Icc (0:ℝ) 1, G (Function.update x i t) := by
    cases n with
    | zero => exact i.elim0
    | succ n => exact hg.line_full i x
  simp_rw [hf.line_full,he _ (hf.v_good d),V_integral,join_cons,← Fin.cons_update]
  simp only [join_cons] at hi
  exact integral_integral_swap hi

lemma Regular.line_int (hf : Regular F) (i : Fin (n+1)) (x : Vec n) (d : ℝ) :
    IntegrableOn (fun s => line i F (join s x)) (Icc (0:ℝ) d) volume := by
  have h := hf.trial.raw i
  let y (s : ℝ) := fun j => (join s x) (i.succAbove j)
  have hm : Measurable y := by
    refine Measurable.of_eval fun j => ?_
    exact (measurable_pi_apply _).comp
      (join_meas.comp (measurable_id.prodMk (show Measurable (fun _ : ℝ => x) from measurable_const)))
  have hy : Measurable (fun s => T_op i F (y s)) := by
    have hi : Measurable (fun p : Vec n × ℝ => F (i.insertNth p.2 p.1)) :=
      hf.meas.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.measurable.comp
        measurable_swap)
    simp only [T_op,hf.trial.extended]
    exact hi.stronglyMeasurable.integral_prod_right'.measurable.comp hm
  obtain ⟨B,hB,hb⟩ := hf.bdd
  rw [h]
  refine (integrableOn_const (C:=B*volume.real (Icc (0:ℝ) 1))
    isCompact_Icc.measure_lt_top.ne).mono' hy.aestronglyMeasurable ?_
  refine Eventually.of_forall fun s => ?_
  rw [← h,hf.line_full]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    fun _ _ => by rw [Real.norm_of_nonneg (hf.pos _)];exact hb _

end
end MaynardTaoAnalytic.Rates
