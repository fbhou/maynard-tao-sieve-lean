module

public import MaynardTaoAnalytic.MarginalAngle

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A truncated marginal propagates a positive supersolution.
All integrations are on the full positive orthant after zero extension. -/
open Set
variable {n : ℕ} {F E : Vec (n+1) → ℝ} {L T : ℝ} {j : ℕ}

/-- The extra inequality on the marginal of the error prevents
loss amplification over many normalizations. -/
structure Step (L T : ℝ) (j : ℕ) (F : Vec (n+1) → ℝ) : Prop extends UnitTrial F where
  remainder : ∃ E : Vec (n+1) → ℝ, Regular E ∧
    radiusNorm E ≤ 2*j*width L ∧
    (∀ᵐ x ∂volume, T*F x ≤ (∑ i,line i F x)+E x) ∧
    (∀ y, V (width L) E y ≤ j*width L*marginal F y)

lemma line_nonneg {F : Vec n → ℝ} (hf : Regular F) (i : Fin n) (x : Vec n) :
    0 ≤ line i F x := integral_nonneg fun _ => hf.pos _

lemma ground_step (g : Ground n) (L : ℝ) : Step L (Mk_val (n+1)) 0 g.raw := by
  have h := ground_trial g
  have hf := h.toRegular
  refine ⟨h,fun _ => 0,Regular.zero _,?_,?_,?_⟩
  · simp [radiusNorm,mass]
  · have ha : A_u (ones (n+1)) g.v = ∑ i,A_op i g.v := by
      simp only [A_u,ones,sum_apply,one_smul]
    have hl : hf.trial.lift = g.v := Lp.ext (hf.trial.ae.trans g.ae.symm)
    have he : Mk_val (n+1) • g.v = ∑ i,A_op i g.v := g.eig.symm.trans ha
    have heq : ∀ᵐ x ∂μSimplex (n+1), Mk_val (n+1)*g.raw x = ∑ i,line i g.raw x := by
      have hx := Lp.coeFn_smul (Mk_val (n+1)) g.v
      rw [he] at hx
      have hraw (i) := hf.trial.axis_ae i
      simp only [hl] at hraw
      filter_upwards [hx,g.ae,Lp.coeFn_fun_finsetSum Finset.univ (fun i => A_op i g.v),
        eventually_all.mpr hraw] with x h₁ h₂ h₃ h₄
      rw [h₃,Pi.smul_apply,smul_eq_mul,h₂] at h₁
      exact h₁.symm.trans (Finset.sum_congr rfl fun i _ => h₄ i)
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp heq] with x hx
    by_cases hs : x ∈ simplex (n+1)
    · rw [hx hs,add_zero]
    rw [g.off x hs,mul_zero,add_zero]
    exact Finset.sum_nonneg fun i _ => line_nonneg hf i x
  · intro y;simp [V,trunc]

lemma Step.quality (h : Step L T j F) :
    T-2*j*width L ≤ power F := by
  have hf := h.toRegular
  obtain ⟨E,he,hb,hq,_⟩ := h.remainder
  have heq : (∫ x, F x*E x) ≤ 2*j*width L := by
    rw [hf.inner he]
    refine (real_inner_le_norm _ _).trans ?_
    rw [h.toUnitTrial.norm,one_mul,← he.norm_eq]
    exact hb
  have hi (i) (_ : i ∈ Finset.univ) := hf.trial.mixed_int hf.trial i
  have ha : T*(∫ x,F x^2) ≤ (∑ i,∫ x,F x*line i F x) + ∫ x,F x*E x := by
    rw [← integral_const_mul,← integral_finsetSum _ hi,
      ← integral_add (integrable_finsetSum _ hi) (hf.inner_int he)]
    refine integral_mono_ae (hf.trial.sq.const_mul _)
      ((integrable_finsetSum _ hi).add (hf.inner_int he)) ?_
    filter_upwards [hq] with x hx
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hx (hf.pos x)]
  change T*mass F ≤ power F + _ at ha
  rw [h.unit,mul_one] at ha;linarith

lemma V_identity (hf : Regular F) {d : ℝ} (hd : 0 ≤ d) (x : Vec n) :
    (∫ s in Icc (0:ℝ) d,line 0 F (join s x)) = d * marginal F x := by
  have he (s : ℝ) : line 0 F (join s x) = marginal F x := by
    rw [hf.trial.raw,A_raw,marginal]
    simp only [join,Fin.insertNth_apply_succAbove]
  simp_rw [he]
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hd]


lemma Regular.join_int (hf : Regular F) (d : ℝ) (x : Vec n) :
    IntegrableOn (fun s => F (join s x)) (Icc (0:ℝ) d) volume := by
  exact hf.int_on isCompact_Icc.measure_lt_top.ne (join_meas.comp
    (measurable_id.prodMk (show Measurable (fun _ : ℝ => x) from measurable_const)))

lemma propagate (hf : Regular F) (he : Regular E) {d p : ℝ} (hd : 0 ≤ d)
    (h : ∀ᵐ x ∂volume, T*F x ≤ (∑ i,line i F x)+E x)
    (hg : ∀ y, V d E y ≤ p*marginal F y) :
    ∀ᵐ y ∂volume, T*V d F y ≤ (∑ i,line i (V d F) y)+(p+d)*marginal F y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
  have hp : ∀ᵐ z : ℝ × Vec n ∂(volume.prod volume),
      T*F (join z.1 z.2) ≤ (∑ i,line i F (join z.1 z.2))+E (join z.1 z.2) := by
    rw [← Measure.volume_eq_prod]
    exact hmp.quasiMeasurePreserving.ae h
  have hs : ∀ᵐ z : Vec n × ℝ ∂(volume.prod volume),
      T*F (join z.2 z.1) ≤ (∑ i,line i F (join z.2 z.1))+E (join z.2 z.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with y hy
  have hi (i) (_ : i ∈ Finset.univ) := hf.line_int i y d
  have hub : (∫ s in Icc (0:ℝ) d,T*F (join s y)) ≤
      ∫ s in Icc (0:ℝ) d,(∑ i,line i F (join s y))+E (join s y) := by
    exact integral_mono_ae ((hf.join_int d y).const_mul _)
      ((integrable_finsetSum _ hi).add (he.join_int d y)) (ae_restrict_of_ae hy)
  rw [integral_const_mul,← V_integral,
    integral_add (integrable_finsetSum _ hi) (he.join_int d y),integral_finsetSum _ hi,
    Fin.sum_univ_succ,V_identity hf hd,← V_integral] at hub
  simp_rw [hf.line_swap] at hub
  linarith [hg y]

lemma line_factor {F : Vec n → ℝ} (a : ℝ) (i : Fin n) (x : Vec n) :
    line i (fun z => a*F z) x = a * line i F x := integral_const_mul _ _

lemma radius_factor {G : Vec n → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    radiusNorm (fun x => a * G x) = a * radiusNorm G := by
  simp only [radiusNorm,mass,mul_pow,integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

variable {U : Vec (n+2) → ℝ}

theorem Step.advance (h : Step L T j U) (hl : Zone L)
    (hu : UnitTrial (nextTrial L U))
    (hc : 0 < radiusNorm (marginal U))
    (hβ : radiusNorm (marginal U)/2 ≤ radiusNorm (V (width L) U)) :
    Step L T (j+1) (nextTrial L U) := by
  let d := width L
  let b := radiusNorm (V d U)
  let a := ((j:ℝ)+1)*d*b⁻¹
  have hpos : 0 < b := (half_pos hc).trans_le hβ
  have hd : 0 < d := width_pos hl.pos
  have ha : 0 ≤ a := by unfold a;positivity
  obtain ⟨E,he,_,h₁,h₂⟩ := h.remainder
  refine ⟨hu,fun x => a*marginal U x,h.toRegular.marginal_good.scale ha,?_,?_,?_⟩
  · rw [radius_factor ha,Nat.cast_succ]
    have hle : b⁻¹ * radiusNorm (marginal U) ≤ 2 := by
      rw [inv_mul_eq_div,div_le_iff₀ hpos]
      change radiusNorm (marginal U)/2 ≤ b at hβ
      linarith
    unfold a
    change _ ≤ _ * d
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ ((j:ℝ)+1)*d by positivity)]
  · have hp := propagate h.toRegular he hd.le h₁ h₂
    filter_upwards [hp] with y hy
    change T*(b⁻¹*V d U y) ≤ (∑ i,line i (fun z => b⁻¹*V d U z) y)+a*marginal U y
    simp_rw [line_factor,← Finset.mul_sum]
    unfold a
    linarith [mul_le_mul_of_nonneg_left hy (inv_pos.mpr hpos).le]
  · intro y
    unfold nextTrial
    rw [V_scale,h.toRegular.V_marginal h.sym,Nat.cast_succ,marginal_scale]
    change a*marginal (V d U) y ≤ ((j:ℝ)+1)*d*(b⁻¹*marginal (V d U) y)
    unfold a;exact le_of_eq (by ring)

end
end MaynardTaoAnalytic.Rates
