module

public import MaynardTaoAnalytic.TaperFiber

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Transfer the section approximation to the tapered marginal. -/
open Set
namespace Ground
variable {n : ℕ} (u : Ground n) {b k T m α : ℝ}

def trimmed (b k : ℝ) (x : Vec (n+1)) := (Icc (0:ℝ) (k/b)).indicator
  (fun t => (taper b).val t * u.raw x) (x 0)

lemma trim_meas (b k : ℝ) : Measurable (u.trimmed b k) := by
  change Measurable ({x : Vec (n+1) | x 0 ∈ Icc (0:ℝ) (k/b)}.indicator
    fun x => (taper b).val (x 0) * u.raw x)
  exact (((taper b).meas.comp (measurable_pi_apply _)).mul u.meas).indicator
    (measurableSet_Icc.preimage (measurable_pi_apply _))

lemma trim_range (b k : ℝ) (x : Vec (n+1)) : 0 ≤ u.trimmed b k x ∧ u.trimmed b k x ≤ u.raw x := by
  unfold trimmed
  by_cases hx : x 0 ∈ Icc (0:ℝ) (k/b)
  · rw [indicator_of_mem hx]
    exact ⟨mul_nonneg ((taper b).pos _) (u.pos _),
      mul_le_of_le_one_left (u.pos _) ((taper b).le _)⟩
  rw [indicator_of_notMem hx]
  exact ⟨le_rfl,u.pos _⟩

lemma trim_extend (b k : ℝ) : onSimplex (n+1) (u.trimmed b k) = u.trimmed b k := by
  ext x;by_cases hx : x ∈ simplex (n+1)
  · rw [onSimplex,indicator_of_mem hx]
  · rw [onSimplex,indicator_of_notMem hx]
    exact (u.trim_range b k x).1.antisymm ((u.trim_range b k x).2.trans_eq (u.off _ hx))

lemma trim_fiber (b k : ℝ) (x : Vec n) :
    T_op 0 (u.trimmed b k) x = ∫ t in Icc (0:ℝ) (k/b),
      (taper b).val t * u.raw ((0:Fin (n+1)).insertNth t x) := by
  rw [T_op,u.trim_extend,← integral_indicator measurableSet_Icc]
  congr 1

lemma trim_int (b k : ℝ) :
    Integrable (fun x => (T_op 0 (u.trimmed b k) x)^2) volume := by
  obtain ⟨B,_,hB⟩ := u.bdd
  have hm : MemLp (u.trimmed b k) 2 (μSimplex (n+1)) := by
    refine MemLp.of_bound (u.trim_meas _ _).aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (u.trim_range b k x).1]
    exact (u.trim_range b k x).2.trans (hB x)
  exact (T_op_sq_integrable 0 (hm.toLp _)).congr
    ((T_congr 0 (MemLp.coeFn_toLp hm)).pow_const 2)

lemma raw_ae : onSimplex (n+1) u.v =ᵐ[volume] u.raw := by
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp u.ae] with x hx
  by_cases h : x ∈ simplex (n+1)
  · rw [onSimplex,indicator_of_mem h,hx h]
  · rw [onSimplex,indicator_of_notMem h,u.off x h]

def error (T m : ℝ) (p : ℝ × Vec n) :=
  (u.raw ((0:Fin (n+1)).insertNth p.1 p.2) - coeff T m p.1 * T_op 0 u.v p.2)^2

lemma error_int (hm : 0 ≤ m) (ht : m < T) :
    Integrable (u.error T m) (volume.prod volume) ∧
    (∫ p, u.error T m p ∂volume.prod volume) =
      ∫ x, (onSimplex (n+1) u.v x - profile T m 0 u.v x)^2 := by
  let F x := (u.raw x - profile T m 0 u.v x)^2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
  have he : u.error T m = F ∘ e.symm := by
    ext p
    change _ = F ((0:Fin (n+1)).insertNth p.1 p.2)
    simp only [F,error,profile,A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [he,← Measure.volume_eq_prod]
  constructor
  · have h₁ := (L2Simplex.integrable_sq_onSimplex u.v).congr (u.raw_ae.pow_const 2)
    have h₂ := (profile_sq 0 u.v hm ht).1
    have h₃ : Measurable (fun x => u.raw x * profile T m 0 u.v x) := by
      have hn : Measurable (T_op 0 u.v) := by
        have ha := ((Lp.stronglyMeasurable u.v).measurable.indicator (simplex_measurableSet _))
        have hi : Measurable (fun p : Vec n × ℝ => onSimplex (n+1) u.v
            ((0:Fin (n+1)).insertNth p.2 p.1)) := by
          apply ha.comp
          refine Measurable.of_eval fun j => ?_
          refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
          · simp only [Fin.insertNth_apply_same];exact measurable_snd
          · intro l;simp only [Fin.insertNth_apply_succAbove];fun_prop
        exact hi.stronglyMeasurable.integral_prod_right'.measurable
      have hc : Measurable (coeff T m) := by unfold coeff denom;exact Measurable.indicator (by fun_prop) measurableSet_Icc
      exact u.meas.mul ((hc.comp (measurable_pi_apply _)).mul (hn.comp
        (Measurable.of_eval fun j => measurable_pi_apply _)))
    apply (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
    have hi : Integrable F volume := by
      refine ((h₁.add h₂).const_mul 2).mono' ?_ ?_
      · have he' : F = fun x => (u.raw x)^2 + (profile T m 0 u.v x)^2 -
            2*(u.raw x*profile T m 0 u.v x) := by ext;unfold F;ring
        rw [he']
        exact (h₁.aestronglyMeasurable.add h₂.aestronglyMeasurable).sub
          (aestronglyMeasurable_const.mul h₃.aestronglyMeasurable)
      · exact Eventually.of_forall fun x => by
          simp only [F,Pi.add_apply,Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
          linarith [sq_nonneg (u.raw x + profile T m 0 u.v x)]
    exact hi
  · refine (hmp.integral_comp' (g:=F)).trans ?_
    apply integral_congr_ae
    filter_upwards [u.raw_ae] with x hx
    rw [hx]

lemma raw_fiber_pos (x : Vec n) : 0 ≤ T_op 0 u.raw x := by
  exact integral_nonneg fun t => by
    unfold onSimplex indicator
    split_ifs <;> first | exact u.pos _ | exact le_rfl

theorem trim_bound {N : ℝ} (hN : 0 < N) (hT : 0 < T) (hm : 0 ≤ m) (ht : m < T)
    (hd : T-m ≤ 1/N) (hk : 0 < k) (ha : 0 < α) (hcut : k/(N*T) ≤ 1) :
    (1-α)*(gain k/T)^2 * J_func 0 u.v ≤ J_func 0 (u.trimmed (N*T) k) +
      (k/(N*T))/α * (∫ x, (onSimplex (n+1) u.v x - profile T m 0 u.v x)^2) := by
  let d := k/(N*T)
  let E (x : Vec n) := ∫ t : ℝ, u.error T m (t,x)
  obtain ⟨hi,he⟩ := u.error_int hm ht
  rw [← he,integral_prod_symm _ hi]
  unfold J_func
  rw [← integral_const_mul,← integral_const_mul,← integral_add (u.trim_int _ _)
    (hi.integral_prod_right.const_mul _)]
  refine integral_mono_ae ((T_op_sq_integrable 0 u.v).const_mul _)
    ((u.trim_int _ _).add (hi.integral_prod_right.const_mul _)) ?_
  have hsw := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hi
  filter_upwards [hsw.prod_right_ae,T_congr 0 u.ae] with x hx hval
  have hi' : Integrable (fun t => u.error T m (t,x)) volume := hx
  have hpos : 0 ≤ T_op 0 u.v x := (u.raw_fiber_pos x).trans hval.ge
  let F (t) := u.raw ((0:Fin (n+1)).insertNth t x)
  have hF : IntegrableOn (fun t => (taper (N*T)).val t * F t) (Icc 0 d) volume := by
    obtain ⟨B,_,hb⟩ := u.bdd
    have hf : Measurable F := by
      apply u.meas.comp
      refine Measurable.of_eval fun j => ?_
      refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
      · simp only [Fin.insertNth_apply_same];exact measurable_id
      · intro l;simp only [Fin.insertNth_apply_succAbove];exact measurable_const
    refine (integrableOn_const (C:=B) isCompact_Icc.measure_lt_top.ne).mono'
      (((taper _).meas.mul hf).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((taper _).pos _),abs_of_nonneg (u.pos _)]
    exact (mul_le_of_le_one_left (u.pos _) ((taper _).le _)).trans (hb _)
  let E' (t) := (F t - (denom T m t)⁻¹*T_op 0 u.v x)^2
  have heq (t) (ht : t ∈ Icc 0 d) : u.error T m (t,x) = E' t := by
    rw [error,coeff,indicator_of_mem (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans hcut⟩)]
  have hE : IntegrableOn E' (Icc 0 d) volume :=
    hi'.integrableOn.congr ((ae_restrict_mem measurableSet_Icc).mono heq)
  have hl : (∫ t in Icc 0 d, E' t) ≤ E x := by
    rw [← setIntegral_congr_fun measurableSet_Icc heq]
    exact setIntegral_le_integral hi' (Eventually.of_forall fun _ => sq_nonneg _)
  rw [u.trim_fiber]
  have hb := fiber_taper hN hT hm ht hd hk ha hpos F hF hE
  rw [mul_pow,← mul_assoc] at hb
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hl (by positivity)) _)

end Ground
end
end MaynardTaoAnalytic.Fock
