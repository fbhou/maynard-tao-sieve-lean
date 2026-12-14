module

public import MaynardTaoAnalytic.CriticalMass

@[expose] public section

/-! Convergence in mean square at the critical transition. The argument
uses two affine localizations and needs only a vanishing spectral deficit. -/
namespace MaynardTaoAnalytic
open Real Set Filter Finset Topology MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section
variable {n : ℕ} {u : Fin (n+1) → ℝ}

private lemma shift_norm {f : L2Simplex (n+1)} (hf : ‖f‖ = 1)
    (S : Finset (Fin (n+1))) {t : ℝ} (ht : |t| = 2) :
    1 ≤ ‖t • f + groupAxis S f‖ ∧ ‖t • f + groupAxis S f‖ ≤ 3 := by
  have hx := groupAxis_norm S f
  have hl := norm_sub_le (t • f + groupAxis S f) (groupAxis S f)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,ht,hf] at hl
  have hh := norm_add_le (t • f) (groupAxis S f)
  rw [norm_smul,Real.norm_eq_abs,ht,hf] at hh
  constructor <;> linarith

private lemma shift_cost {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f)
    (x : L2Simplex (n+1)) (t : ℝ) :
    q*‖t • f+x‖^2 - ⟪t • f+x,A_u u (t • f+x)⟫ = q*‖x‖^2 - ⟪x,A_u u x⟫ := by
  have h : ⟪f,A_u u x⟫ = q * ⟪f,x⟫ := by
    rw [← show ⟪A_u u f,x⟫ = ⟪f,A_u u x⟫ from A_u_isSymmetric u _ _,he,real_inner_smul_left]
  simp only [← real_inner_self_eq_norm_sq,map_add,map_smul,he,inner_add_left,inner_add_right,
    real_inner_smul_left,inner_smul_right,h]
  ring

private lemma shift_deficit (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f) (hf : ‖f‖ = 1)
    (hq : 256 ≤ q) (hd : M_var u - q ≤ 1/2)
    (S : Finset (Fin (n+1))) {t : ℝ} (ht : |t| = 2) :
    let g := t • f + groupAxis S f
    let G := ‖g‖⁻¹ • g
    M_var u - ⟪G,A_u u G⟫ ≤ 2*(M_var u-q) + 38/M_var u := by
  intro g G
  have hqm : q ≤ M_var u := by simpa [eigen_energy he hf,hf] using inner_A_u_le_M_var u f
  have hm : 0 < M_var u := by linarith
  have h₁ : 1 ≤ ‖g‖ := (shift_norm hf S ht).1
  have h₂ : 0 < ‖g‖ := by linarith
  have h₃ : q*‖g‖^2 - ⟪g,A_u u g⟫ ≤ (M_var u-q) + 38/M_var u := by
    rw [shift_cost he]
    exact groupAxis_localization (fun i => (hu i).le) hu1 he hf (by linarith)
      (by linarith) (mass_near_norm hu hu1 hq hd) S
  have h₄ := mul_le_of_le_one_right (show 0 ≤ (M_var u-q)+38/M_var u from
    add_nonneg (sub_nonneg.mpr hqm) (by positivity)) (show (‖g‖^2)⁻¹ ≤ 1 by
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h₁))
  have h₅ : q - ⟪G,A_u u G⟫ = (q*‖g‖^2 - ⟪g,A_u u g⟫) * (‖g‖^2)⁻¹ := by
    unfold G; rw [map_smul,real_inner_smul_left,inner_smul_right]; field_simp
  linarith [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (‖g‖^2)⁻¹)]

private def residual (S : Finset (Fin (n+1))) (θ : ℝ) (f : L2Simplex (n+1)) :=
  ⟪groupAxis S f,f⟫ - θ * ‖f‖^2

private lemma polarize (S : Finset (Fin (n+1))) (θ : ℝ) (f : L2Simplex (n+1)) :
    (residual S θ ((2:ℝ) • f + groupAxis S f) - residual S θ ((-2:ℝ) • f + groupAxis S f)
       - 8*θ*residual S θ f)/8 = ‖groupAxis S f - θ • f‖^2 := by
  simp only [residual,← real_inner_self_eq_norm_sq,map_add,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,inner_smul_right]
  rw [groupAxis_symm S (groupAxis S f) f,real_inner_comm f (groupAxis S f)]
  ring

lemma groupAxis_variance (S : Finset (Fin (n+1))) (θ : ℝ) (f : L2Simplex (n+1)) :
    ‖groupAxis S f - θ • f‖^2 =
      ∫ x in simplex (n+1), ((∑ i ∈ S,x i)-θ)^2*(f x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (groupAxis S f) (θ • f),Lp.coeFn_smul θ f,groupAxis_ae S f]
    with x hx hy hz
  simp only [Real.inner_apply,hx,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul,hz]; ring

/-- Mean-square convergence of the appended coordinate sum, in fact for
every sequence of eigenvectors with deficit tending to zero. -/
theorem critical_mean_square {b D z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    {k : ℕ → ℕ} (S : ∀ n, Finset (Fin (k n + 1))) (hcard : ∀ n, ((S n)ᶜ).card = n)
    (hd : Tendsto (fun n => ((S n).card:ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D))
    (u : ∀ n, Fin (k n + 1) → ℝ)
    (hu : ∀ n i, u n i = if i ∈ S n then b else 1)
    (F : ∀ n, L2Simplex (k n + 1)) (hn : ∀ n, ‖F n‖ = 1)
    (q : ℕ → ℝ) (he : ∀ n, A_u (u n) (F n) = q n • F n)
    (hne : Tendsto (fun n => M_var (u n) - q n) atTop (𝓝 0)) :
    let θ := (D * exp (-z/b) / b) / (exp (-z) + D * exp (-z/b) / b)
    Tendsto (fun n => ∫ x in simplex (k n+1), ((∑ i ∈ S n,x i)-θ)^2*(F n x)^2)
      atTop (𝓝 0) := by
  intro θ
  have hu0 (n i) : 0 < u n i := by rw [hu]; split <;> first | exact hb | exact zero_lt_one
  have hu1 (n i) : u n i ≤ 1 := by rw [hu]; split <;> first | exact hb1 | exact le_rfl
  have hm := norm_tendsto_of_units S hcard u hu0 hu1 (fun n i hi => by rw [hu,ite_eq_right hi])
  have hq : Tendsto q atTop atTop := by
    refine (hm.atTop_add hne.neg).congr fun n => ?_
    ring
  have hf : Tendsto (fun n => residual (S n) θ (F n)) atTop (𝓝 0) := by
    have hdef : Tendsto (fun n => M_var (u n) - ⟪F n,A_u (u n) (F n)⟫) atTop (𝓝 0) :=
      hne.congr fun n => by rw [eigen_energy (he n) (hn n)]
    have hs := (critical_mass_share hb hb1 hD hz S hcard hd u hu F hn hdef).sub_const θ
    change Tendsto _ _ (𝓝 (θ-θ)) at hs
    rw [sub_self] at hs
    exact hs.congr fun n => by simp only [residual,hn,one_pow,mul_one]
  let g (t : ℝ) n := t • F n + groupAxis (S n) (F n)
  have hg (t : ℝ) (ht : |t| = 2) : Tendsto (fun n => residual (S n) θ (g t n)) atTop (𝓝 0) := by
    let G n := ‖g t n‖⁻¹ • g t n
    have hnorm n : 1 ≤ ‖g t n‖ ∧ ‖g t n‖ ≤ 3 := shift_norm (hn n) _ ht
    have hpos n : 0 < ‖g t n‖ := lt_of_lt_of_le zero_lt_one (hnorm n).1
    have hG n : ‖G n‖ = 1 := by
      unfold G; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos n)),
        inv_mul_cancel₀ (hpos n).ne']
    have hdG : Tendsto (fun n => M_var (u n) - ⟪G n,A_u (u n) (G n)⟫) atTop (𝓝 0) := by
      have hbound := (hne.const_mul 2).add
        (tendsto_const_nhds.div_atTop hm : Tendsto (fun n => 38/M_var (u n)) atTop (𝓝 0))
      rw [mul_zero,add_zero] at hbound
      refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr ?_) ?_ hbound
      · simpa [hG] using inner_A_u_le_M_var (u n) (G n)
      · filter_upwards [hq.eventually (eventually_ge_atTop 256),
          hne.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hnq hnd
        exact shift_deficit (hu0 n) (hu1 n) (he n) (hn n) hnq hnd.le (S n) ht
    have hl := (critical_mass_share hb hb1 hD hz S hcard hd u hu G hG hdG).sub_const θ
    change Tendsto _ _ (𝓝 (θ-θ)) at hl
    rw [sub_self] at hl
    rw [tendsto_zero_iff_norm_tendsto_zero] at hl ⊢
    have h9 := hl.const_mul 9
    rw [mul_zero] at h9
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h9
    have hres : residual (S n) θ (g t n) =
        ‖g t n‖^2 * (⟪groupAxis (S n) (G n),G n⟫ - θ) := by
      unfold residual G
      rw [map_smul,real_inner_smul_left,inner_smul_right]
      have hne' := hpos n
      field_simp
    rw [hres,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hnorm n).2,hpos n]) (norm_nonneg _)
  have hh := (((hg 2 (by norm_num)).sub (hg (-2) (by norm_num))).sub
    (hf.const_mul (8*θ))).div_const 8
  rw [sub_zero,mul_zero,sub_zero,zero_div] at hh
  exact hh.congr fun n => (polarize (S n) θ (F n)).trans (groupAxis_variance _ _ _)

/-- In particular, the spectral window in Theorem 1.2(c) suffices. -/
theorem critical_mean_square_log_window {b D z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    {k : ℕ → ℕ} (S : ∀ n, Finset (Fin (k n + 1))) (hcard : ∀ n, ((S n)ᶜ).card = n)
    (hd : Tendsto (fun n => ((S n).card:ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D))
    (u : ∀ n, Fin (k n + 1) → ℝ)
    (hu : ∀ n i, u n i = if i ∈ S n then b else 1)
    (F : ∀ n, L2Simplex (k n + 1)) (hn : ∀ n, ‖F n‖ = 1)
    (q : ℕ → ℝ) (he : ∀ n, A_u (u n) (F n) = q n • F n)
    (hwin : ∀ᶠ n in atTop, M_var (u n) - 1 / log (k n + 1 : ℝ) ≤ q n) :
    let θ := (D * exp (-z/b) / b) / (exp (-z) + D * exp (-z/b) / b)
    Tendsto (fun n => ∫ x in simplex (k n+1), ((∑ i ∈ S n,x i)-θ)^2*(F n x)^2)
      atTop (𝓝 0) := by
  refine critical_mean_square hb hb1 hD hz S hcard hd u hu F hn q he ?_
  have hk : Tendsto (fun n => (k n : ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    have hc := card_le_univ ((S n)ᶜ)
    rw [hcard,Fintype.card_fin] at hc
    exact_mod_cast hc
  refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr ?_)
    (hwin.mono fun _ h => by simp only [Function.comp_apply]; linarith)
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_log_atTop.comp hk))
  simpa [eigen_energy (he n) (hn n),hn n] using inner_A_u_le_M_var (u n) (F n)

end
end MaynardTaoAnalytic
