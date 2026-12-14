module

public import MaynardTaoAnalytic.MomentInduction

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Rescale an arbitrary compact interval of positive weights and
translate the joint bounds to the logarithm of the dimension. -/
open Rates Topology
variable {a B : ℝ}

lemma norm_box (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {v : Fin (n+1) → ℝ}, (∀ i,a ≤ v i) → (∀ i,v i ≤ 1) →
      a/2*sizeLog n ≤ M_var v ∧ M_var v ≤ 2*sizeLog n := by
  have h₀ := sieveConstant_spec.2.1.comp (tendsto_add_atTop_nat 1)
  filter_upwards [h₀.eventually (gt_mem_nhds (show sieveConstant < 1 by
    linarith [sieveConstant_spec.1.2])),sizeLog_top.eventually (eventually_ge_atTop 2)] with n h hL
  change Mk_val (n+1) - sizeLog n < 1 at h
  intro v hl hu
  have h₁ : sizeLog n + sieveConstant ≤ Mk_val (n+1) := sieveConstant_spec.2.2 _ (by omega)
  have h₂ : sizeLog n / 2 ≤ Mk_val (n+1) := by
    linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds]
  constructor
  · let e := fun _ : Fin (n+1) => (1:ℝ)
    have hs : ∀ i, (a • e) i = a := fun i => by simp [e]
    have hm := M_var_mono (u:=a • e) (v:=v) (fun i => by rw [hs];exact ha.le)
      (fun i => by rw [hs];exact hl i)
    rw [M_var_smul ha.le] at hm
    refine le_trans ?_ hm
    change _ ≤ a * Mk_val (n+1)
    linarith [mul_le_mul_of_nonneg_left h₂ ha.le]
  · exact le_trans (M_var_mono (fun i => ha.le.trans (hl i)) hu)
      (show Mk_val (n+1) ≤ 2*sizeLog n by linarith)

lemma scaled_norm (hB : 0 < B) {n : ℕ} (u : Fin (n+1) → ℝ) :
    M_var (B⁻¹ • u) = M_var u/B := by rw [M_var_smul (inv_pos.mpr hB).le,inv_mul_eq_div]

lemma scaled_eigen (B : ℝ) {n : ℕ} {u : Fin (n+1) → ℝ}
    {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f) :
    A_u (B⁻¹ • u) f = (q/B) • f := by
  rw [rescaled_operator,smul_apply,he,smul_smul,inv_mul_eq_div]

lemma uniform_window (ha : 0 < a) (hB : 0 < B) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ}, (∀ i,a ≤ u i) → (∀ i,u i ≤ B) →
      ∀ {f : L2Simplex (n+1)}, ‖f‖ = 1 → ∀ {q : ℝ}, A_u u f = q • f →
      M_var u - 1/sizeLog n ≤ q →
      let M := M_var (B⁻¹ • u)
      EigenWindow (2/B) (B⁻¹ • u) f (q/B) ∧
        (a/B)/2*sizeLog n ≤ M ∧ D ≤ M := by
  let b := a/B
  have hb : 0 < b := div_pos ha hB
  have hlim := sizeLog_top.const_mul_atTop (show 0 < b/2 by positivity)
  filter_upwards [norm_box hb, sizeLog_top.eventually (eventually_gt_atTop 0),
    hlim.eventually (eventually_ge_atTop (max 256 D))] with n h hl hd
  intro u hlo hup f hf q he hq M
  obtain ⟨h₁,h₂⟩ := scaled_interval hB hlo hup
  obtain ⟨hm,hM⟩ := h h₁ h₂
  have hm0 : 256 ≤ M := ((le_max_left _ _).trans hd).trans hm
  have hm' : D ≤ M := ((le_max_right _ _).trans hd).trans hm
  have hp i := hb.trans_le (h₁ i)
  refine ⟨⟨fun i => (hp i).le,h₂,hf,scaled_eigen B he,le_trans (by norm_num) hm0,
    mass_near_norm hp h₂ hm0 (by linarith),by positivity,?_⟩,hm,hm'⟩
  have h₃ : M-q/B ≤ (1/sizeLog n)/B := by
    unfold M
    rw [scaled_norm hB,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hB.le
  refine le_trans (mul_le_mul_of_nonneg_left h₃ (M_var_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hM (by positivity)) ?_
  field_simp
  linarith

theorem uniform_moments (ha : 0 < a) (hB : 0 < B) {j : ℕ} (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ},
      (∀ i,a ≤ u i) → (∀ i,u i ≤ B) → ∀ {f : L2Simplex (n+1)}, ‖f‖ = 1 →
      ∀ {q : ℝ}, A_u u f = q • f → M_var u - 1/sizeLog n ≤ q →
      E f (fun x => slack x^j) + E f (axisSum j) + E f (fun x => (√(z x))^j) ≤
        C / sizeLog n ^ j := by
  let K := 3 * (1 + momentConstant (2/B) j)
  have hk : 0 < K := by
    have h := momentConstant_pos (by positivity : 0 ≤ 2/B) j
    unfold K;positivity
  refine ⟨K / ((a/B)/2)^j,by positivity,?_⟩
  filter_upwards [uniform_window ha hB (limitSize (2/B) j),
    sizeLog_top.eventually (eventually_gt_atTop 0)] with n h hl
  intro u hlo hup f hf q he hq
  obtain ⟨hw,hm,ht⟩ := h hlo hup hf he hq
  have h₁ := coordinate_moments hw hj ht
  have h₂ := add_nonneg (add_nonneg ((slack_test.pow j).pos f) ((axisSum_test hj).pos f))
    ((z_test.sqrt.pow j).pos f)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_assoc,← mul_pow]
  rw [mul_comm _ (a/B/2),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm j) h₂).trans h₁

end
end MaynardTaoAnalytic.Moments
