module

public import MaynardTaoAnalytic.EigenLocalization
public import MaynardTaoAnalytic.CriticalEnergy

@[expose] public section

/-! The first moment of a coordinate sum follows the corresponding
fraction of the energy. -/
namespace MaynardTaoAnalytic
open Real Set Filter Finset Topology
open scoped Classical RealInnerProductSpace
noncomputable section
variable {n : ℕ} {u : Fin (n+1) → ℝ}

lemma mass_near_norm (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    {q : ℝ} (hq : 256 ≤ q) (hd : M_var u - q ≤ 1/2) :
    ∑ i, weightMass (q+1) (u i) ≤ 100 := by
  obtain ⟨t,ht⟩ := (implicit_root_exists_unique hu sieveConstant).exists
  have h : t ≤ q+1 := by
    by_contra! he
    have hl : t - exp (-t/4) ≤ M_var u := (implicit_two_sided hu hu1 (by linarith : 256 ≤ t) ht).1
    have hx : exp (-t/4) ≤ 1/2 := by
      rw [neg_div,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
      linarith [add_one_le_exp (t/4)]
    linarith
  refine le_trans (b := ∑ i, exp (-t/u i)) (sum_le_sum fun i _ => ?_) ?_
  · rw [weightMass,ite_eq_left (hu i),exp_le_exp]
    exact div_le_div_of_nonneg_right (neg_le_neg h) (hu i).le
  · rw [ht]
    exact (exp_le_exp.mpr (show -sieveConstant ≤ 1 by
      linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds])).trans
      (by linarith [exp_one_lt_d9])

theorem group_mass_energy (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    {f : L2Simplex (n+1)} (hf : ‖f‖ = 1) {q : ℝ} (hqf : ⟪f,A_u u f⟫ = q)
    (hq : 256 ≤ q) (hd : M_var u - q ≤ 1/2) (S : Finset (Fin (n+1))) :
    |⟪groupAxis S f,f⟫ - (∑ i ∈ S, u i * J_func i f)/q| ≤ 11000/q := by
  have hm := mass_near_norm hu hu1 hq hd
  have hu0 i := (hu i).le
  have hq0 : 0 < q := by linarith
  have hs := slack_near_threshold (by linarith : 2 ≤ q) hu0 hu1 hm f (by rw [hf,hqf];simp)
  rw [hf,one_pow,mul_one] at hs
  have hsl := slackMass_nonneg f
  have hsum := coord_add_slack f
  rw [hf,one_pow] at hsum
  have hle (V : Finset (Fin (n+1))) :
      ∑ i ∈ V, u i * J_func i f ≤ q * (∑ i ∈ V,coordMass f i) + 11000 := by
    have hV : ∑ i ∈ V, coordMass f i ≤ 1 :=
      (sum_le_univ_sum_of_nonneg (coordMass_nonneg f)).trans (by linarith)
    have hw : ∑ i ∈ V, weightMass (q+1) (u i) ≤ 100 :=
      (sum_le_univ_sum_of_nonneg (fun i => weightMass_nonneg _ _)).trans hm
    have he : exp 1 * ∑ i ∈ V, weightMass (q+1) (u i) ≤ 300 :=
      (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans (by linarith [exp_one_lt_d9])
    refine (sum_le_sum (s := V) (fun i _ => fiber_cost (hu0 i)
      (by linarith [hu1 i] : u i < q+1) f i)).trans ?_
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    have hs' := mul_le_mul_of_nonneg_right he (mul_nonneg (by linarith : 0 ≤ q+1) hsl)
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ q by linarith) hsl]
  rw [groupAxis_form,← mul_div_cancel_right₀ (∑ i ∈ S, coordMass f i) hq0.ne',← sub_div, abs_div,abs_of_pos hq0,div_le_div_iff_of_pos_right hq0]
  have h₁ := hle Sᶜ
  have h₂ := hle S
  rw [inner_A_u_self,← sum_add_sum_compl S] at hqf
  rw [← sum_add_sum_compl S] at hsum
  rw [abs_le]
  constructor <;> linarith [congrArg (q * ·) hsum,mul_nonneg hq0.le hsl]

theorem norm_tendsto_of_units {k : ℕ → ℕ} (S : ∀ n, Finset (Fin (k n + 1)))
    (hcard : ∀ n, ((S n)ᶜ).card = n) (u : ∀ n, Fin (k n + 1) → ℝ)
    (hu : ∀ n i, 0 < u n i) (hu1 : ∀ n i, u n i ≤ 1) (hone : ∀ n i, i ∉ S n → u n i = 1) :
    Tendsto (fun n => M_var (u n)) atTop atTop := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [tendsto_atTop]
  intro C
  filter_upwards [ht.eventually (eventually_ge_atTop (max C 256 + 1 - sieveConstant)),
    eventually_gt_atTop (0:ℕ)] with n hn hn0
  change max C 256 + 1 - sieveConstant ≤ log n at hn
  obtain ⟨t,h⟩ := (implicit_root_exists_unique (hu n) sieveConstant).exists
  have hb : (n:ℝ)*exp (-t) ≤ exp (-sieveConstant) := by
    have he : ∑ i ∈ (S n)ᶜ, exp (-t/u n i) = (n:ℝ)*exp (-t) := by
      rw [sum_congr rfl (g := fun _ => exp (-t)) (fun i hi => by rw [hone n i (mem_compl.mp hi),div_one]),
        sum_const,nsmul_eq_mul,hcard]
    rw [← he,← h]
    exact sum_le_univ_sum_of_nonneg fun _ => (exp_pos _).le
  conv_lhs at hb => lhs; rw [← exp_log (by positivity : (0:ℝ)<n)]
  rw [← exp_add,exp_le_exp] at hb
  have ht' : 256 ≤ t := by linarith [le_max_right C 256]
  have hl : t - exp (-t/4) ≤ M_var (u n) := (implicit_two_sided (hu n) (hu1 n) ht' h).1
  linarith [exp_le_one_iff.mpr (show -t/4 ≤ 0 by linarith),le_max_left C 256]

theorem critical_mass_share {b D z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    {k : ℕ → ℕ} (S : ∀ n, Finset (Fin (k n + 1))) (hcard : ∀ n, ((S n)ᶜ).card = n)
    (hd : Tendsto (fun n => ((S n).card:ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D))
    (u : ∀ n, Fin (k n + 1) → ℝ)
    (hu : ∀ n i, u n i = if i ∈ S n then b else 1)
    (F : ∀ n, L2Simplex (k n + 1)) (hn : ∀ n, ‖F n‖ = 1)
    (hne : Tendsto (fun n => M_var (u n) - ⟪F n, A_u (u n) (F n)⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪groupAxis (S n) (F n), F n⟫)
      atTop (𝓝 ((D * exp (-z/b) / b) / (exp (-z) + D * exp (-z/b) / b))) := by
  have hu0 (n i) : 0 < u n i := by rw [hu]; split <;> first | exact hb | exact zero_lt_one
  have hu1 (n i) : u n i ≤ 1 := by rw [hu]; split <;> first | exact hb1 | exact le_rfl
  have hm := norm_tendsto_of_units S hcard u hu0 hu1 (fun n i hi => by rw [hu,ite_eq_right hi])
  let q n := ⟪F n,A_u (u n) (F n)⟫
  have hq : Tendsto q atTop atTop := by
    refine (hm.atTop_add hne.neg).congr fun n => ?_
    unfold q; ring
  let E n := (∑ i ∈ S n, u n i * J_func i (F n))/q n
  have herr : Tendsto (fun n => ⟪groupAxis (S n) (F n),F n⟫ - E n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop hq : Tendsto (fun n => 11000/q n) atTop (𝓝 0))
    filter_upwards [hq.eventually (eventually_ge_atTop 256),
      hne.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn' hd'
    rw [Real.norm_eq_abs]
    exact group_mass_energy (hu0 n) (hu1 n) (hn n) rfl hn' hd'.le (S n)
  have he := herr.add (critical_energy_share hb hb1 hD hz S hcard hd u hu F hn hne)
  rw [zero_add] at he
  exact he.congr fun n => sub_add_cancel _ _

end
end MaynardTaoAnalytic
