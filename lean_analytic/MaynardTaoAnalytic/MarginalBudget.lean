module

public import MaynardTaoAnalytic.LineAlignment

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Global control of all truncated marginals by the same factor. -/
open Finset
variable {n : ℕ} {F : Vec (n+1) → ℝ} {N L : ℝ}

def trunc (i : Fin (n+1)) (d : ℝ) (F : Vec (n+1) → ℝ) (y : Vec n) :=
  ∫ s in Set.Icc 0 d, F (i.insertNth s y)

def loss (i : Fin (n+1)) (L : ℝ) (F : Vec (n+1) → ℝ) :=
  ∫ y, (trunc i (width L) F y - cutoffFrac L*T_op i F y)^2

lemma axis_integral (hf : Trial F) (i : Fin (n+1)) :
    Integrable (fun x => x i * F x^2) volume ∧ (∫ x, x i * F x^2) = coordMass hf.lift i ∧
    Integrable (fun x => (x i*F x)^2) volume ∧ (∫ x,(x i*F x)^2) = ‖axis i hf.lift‖^2 := by
  let G x := x i * F x
  have hG : Trial G := by
    refine ⟨(measurable_pi_apply _).mul hf.meas,?_,fun x h => hf.supp x (right_ne_zero_of_mul h)⟩
    refine hf.sq.mono' (((measurable_pi_apply _).mul hf.meas).pow_const _).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    by_cases h : F x = 0
    · simp [G,h]
    have hx := simplex_subset_unitCube _ (hf.supp x h) i trivial
    rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hg : hG.lift = axis i hf.lift := by
    apply Lp.ext
    filter_upwards [hG.ae,hf.ae,axis_ae i hf.lift] with x hg hx he
    rw [hg,he,hx]
  refine ⟨?_,?_,hG.sq,?_⟩
  · refine hf.sq.mono' ((measurable_pi_apply _).aestronglyMeasurable.mul
      hf.sq.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    by_cases h : F x = 0
    · simp [h]
    have hx := simplex_subset_unitCube _ (hf.supp x h) i trivial
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) hx.2
  · rw [coordMass,← integral_indicator (simplex_measurableSet _)]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp hf.ae] with x hx
    by_cases h : x ∈ simplex _
    · rw [Set.indicator_of_mem h,hx h]
    · rw [Set.indicator_of_notMem h,not_ne_iff.mp (mt (hf.supp x) h)];ring
  · rw [← hg,hG.norm]

lemma cost_integral (hf : Trial F) (i : Fin (n+1)) (N L : ℝ) :
    Integrable (fun x => cost N L (x i) * F x^2) volume ∧
    (∫ x, cost N L (x i) * F x^2) =
      1/(N*L)*‖hf.lift‖^2 + coordMass hf.lift i + L*‖axis i hf.lift‖^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := axis_integral hf i
  have he (x : Vec (n+1)) : cost N L (x i) * F x^2 =
      1/(N*L)*F x^2 + x i * F x^2 + L*(x i * F x)^2 := by unfold cost;ring
  simp_rw [he]
  have hi : Integrable (fun x => 1/(N*L)*F x^2 + x i * F x^2) volume :=
    (hf.sq.const_mul _).add h₁
  refine ⟨hi.add (h₃.const_mul _),?_⟩
  rw [integral_add hi (h₃.const_mul _),integral_add (hf.sq.const_mul _) h₁,integral_const_mul,
    integral_const_mul,hf.norm,h₂,h₄]

lemma loss_bound (hf : Trial F) (i : Fin (n+1))
    (hN : 0 < N) (hL : 1 < L) (hne : N ≤ exp L) (hbig : L^7 ≤ exp L)
    (hb : 0 < shortLog L) :
    loss i L F ≤ longLog L/(L+1) * ((L+1) *
      (1/(N*L)*‖hf.lift‖^2 + coordMass hf.lift i + L*‖axis i hf.lift‖^2) - J_func i F) := by
  obtain ⟨hi,he⟩ := cost_integral hf i N L
  let W (y : Vec n) := ∫ t : ℝ,cost N L t * F (i.insertNth t y)^2
  have hw := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hi)
  have ha := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hf.int)
  have hW : Integrable W volume := by
    have h := hw.integral_prod_left
    simp only [Function.comp_apply,Prod.swap,Fin.insertNth_apply_same] at h
    exact h
  have hJ := hf.J_int i
  have heq : (∫ x,cost N L (x i)*F x^2) = ∫ y,W y := by
    rw [slice_integral i hi,integral_integral_swap (slice_integrable i hi)]
    simp only [Fin.insertNth_apply_same,W]
  rw [← he,heq,J_func,← integral_const_mul (L+1),← integral_sub (hW.const_mul _) hJ,
    ← integral_const_mul,loss]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (((hW.const_mul _).sub hJ).const_mul _) ?_
  filter_upwards [hw.prod_right_ae,ha.prod_right_ae] with y hy hy'
  have hs (s) (hnt : s ∉ Set.Icc (0:ℝ) 1) : F (i.insertNth s y) = 0 := by
    by_contra hh
    have h := simplex_subset_unitCube _ (hf.supp _ hh) i trivial
    rw [Fin.insertNth_apply_same] at h
    exact hnt h
  simp only [Function.comp_apply,Prod.swap,Fin.insertNth_apply_same] at hy
  rw [T_op,hf.extended]
  exact alignment_line hN hL hne hbig hb hy' hs hy

lemma quotient_raw (hf : Trial F) : quotient hf.lift = ∑ i,J_func i F := by
  rw [quotient,inner_A_u_self]
  refine sum_congr rfl fun i _ => ?_
  rw [ones,one_mul,← inner_A_op_self,← hf.energy_eq,hf.energy_J]

theorem marginal_budget (hf : Trial F) (hL : 16 ≤ L)
    (hne : (↑(n+1:ℕ):ℝ) ≤ exp L) (hbig : L^7 ≤ exp L)
    (hb : 0 < shortLog L) (hn : ‖hf.lift‖ = 1)
    (hq : L-3 ≤ quotient hf.lift)
    (hd : Mk_val (n+1)-quotient hf.lift ≤ 1/(16*L^3)) :
    ∑ i,loss i L F ≤ longLog L/(L+1) * 200 := by
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N;positivity
  have h₁ := sum_le_sum (s:=univ) (fun i _ =>
    loss_bound hf i hN (by linarith : 1 < L) hne hbig hb)
  rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,hn,one_pow,mul_one,
    ← quotient_raw hf] at h₁
  have hz := unweighted_moment hL hne hn hq hd
  have ht := coord_add_slack hf.lift
  rw [hn,one_pow] at ht
  have hnn : 0 ≤ L * secondMoment hf.lift := mul_nonneg (by linarith)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hx : ∑ i, coordMass hf.lift i ≤ 1 := by linarith [slackMass_nonneg hf.lift]
  have hh : 0 < L := by linarith
  have he : ((n+1:ℕ):ℝ) * (1/(N*L)) = 1/L := by unfold N;field_simp
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg
    (mul_nonneg (by norm_num) (log_nonneg (by linarith))) (by linarith))
  rw [he]
  have h₂ : (L+1)*L*secondMoment hf.lift ≤ 187 := by
    linarith [mul_le_mul_of_nonneg_right hL hnn]
  have h₃ := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ L+1)
  have h₄ : (L+1)*(1/L) ≤ 2 := by rw [mul_one_div,div_le_iff₀ hh];linarith
  unfold secondMoment at h₂
  linarith

end
end MaynardTaoAnalytic.Rates
