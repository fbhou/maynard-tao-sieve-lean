module

public import MaynardTaoAnalytic.DeficitSimplex
public import MaynardTaoAnalytic.ImplicitFormula

@[expose] public section

/-! A uniform quantitative upper bound for the limiting constant. -/
namespace MaynardTaoAnalytic
open Filter Real Topology
open scoped Classical RealInnerProductSpace

namespace Deficit

noncomputable def loss : ℝ := step*margin
lemma loss_pos : 0 < loss := mul_pos step_pos margin_pos
lemma loss_le : loss ≤ 1 := by norm_num [loss, step, margin]

private lemma combine {a L I S Q : ℝ} (ha : 0 < a) (ha' : 2*a < 1) (hL : 1 ≤ L)
    (hsmall : a*L ≤ loss/100) (hi : 0 ≤ I) (hs : 0 ≤ S)
    (hq : Q ≤ L/(1-a) * ((1+10*step*a)*I - step*margin*S))
    (hq' : Q ≤ (L-log 2)/(1-2*a)*(I+S)) :
    Q ≤ (L-loss/16)*I := by
  have hp := loss_pos
  have hu := loss_le
  have hL0 : 0 < L := by linarith
  have he : L/(1-a)*(1+10*step*a) ≤ L+loss/4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have hstep : step ≤ 1 := by norm_num [step]
    linarith [mul_le_of_le_one_left (show 0 ≤ a*L by positivity) hstep,
      mul_le_mul_of_nonneg_left ha'.le hp.le]
  have hA : L ≤ L/(1-a) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hB : (L-log 2)/(1-2*a) ≤ L-1/2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [Real.log_two_gt_d9]
  have hmain : Q ≤ (L+loss/4)*I - L*loss*S := by
    refine hq.trans ?_
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← loss]
    exact sub_le_sub (mul_le_mul_of_nonneg_right he hi)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hp.le) hs)
  have hsec := hq'.trans (mul_le_mul_of_nonneg_right hB (add_nonneg hi hs))
  apply le_of_mul_le_mul_left _ (show 0 < 1+loss by positivity)
  linarith only [hmain, mul_le_mul_of_nonneg_left hsec hp.le, mul_nonneg hp.le hi,
    mul_nonneg hp.le hs, mul_le_of_le_one_left (mul_nonneg hp.le hi) hu]

/-- An explicit eventual improvement on the classical logarithmic ceiling. -/
theorem Mk_log_defect {k : ℕ} (hk : 3 ≤ k) (hL : 1 ≤ log k)
    (hsmall : log k/(k:ℝ) ≤ loss/100) :
    Mk_val k ≤ log k - loss/16 := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  let N : ℝ := (↑(n+1:ℕ):ℝ)
  let a := 1/N
  have hn : 3 ≤ N := by unfold N; exact_mod_cast hk
  have hn0 : 0 < N := by linarith
  have ha : 0 < a := by unfold a; positivity
  have ha2 : 2*a < 1 := by unfold a; field_simp; linarith
  have han : a*N = 1 := one_div_mul_cancel hn0.ne'
  have hc : 0 ≤ log N - loss/16 := by change 1 ≤ log N at hL; linarith [loss_le]
  refine M_var_le_of_bound (fun _ => zero_le_one) hc fun f => ?_
  have h1 := defect_bound ha (by linarith) han f
  have h2 := double_slack_bound ha ha2 han f
  rw [show 1/a = N by unfold a; rw [one_div,one_div,inv_inv]] at h1
  rw [show 1/(2*a) = N/2 by unfold a; field_simp,
    Real.log_div hn0.ne' (by norm_num)] at h2
  exact combine ha ha2 hL (by change log N/N ≤ _ at hsmall; unfold a; rwa [one_div, inv_mul_eq_div])
    (sq_nonneg _) (slackMass_nonneg f) h1 h2

theorem eventually_log_defect :
    ∀ᶠ k : ℕ in atTop, Mk_val k ≤ log k - loss/16 := by
  have hl : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hn := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 3, hl.eventually (eventually_ge_atTop 1),
    hn.eventually (ge_mem_nhds (div_pos loss_pos (by norm_num : (0:ℝ)<100)))] with k hk hL hs
  exact Mk_log_defect hk hL hs

end Deficit

/-- Paper IV, strict negativity of c. All constants here are absolute. -/
theorem sieveConstant_negative : sieveConstant ≤ -(1/(16*10^35)) ∧ sieveConstant < 0 := by
  have h : sieveConstant ≤ -Deficit.loss/16 := by
    apply le_of_tendsto sieveConstant_spec.2.1
    filter_upwards [Deficit.eventually_log_defect] with n hn
    linarith
  constructor
  · norm_num [Deficit.loss,Deficit.step,Deficit.margin] at h ⊢; exact h
  · linarith [Deficit.loss_pos]

theorem exists_Mk_limit_strict :
    ∃ c ∈ Set.Ico (-eulerMascheroniConstant) 0,
      Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c) :=
  ⟨sieveConstant, ⟨sieveConstant_spec.1.1,sieveConstant_negative.2⟩,sieveConstant_spec.2.1⟩

end MaynardTaoAnalytic
