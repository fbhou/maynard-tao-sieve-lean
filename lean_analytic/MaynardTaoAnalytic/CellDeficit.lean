module

public import MaynardTaoAnalytic.CellPenalty

public import MaynardTaoAnalytic.QuantileGrid

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The cell inequality in probability coordinates for every unit
trial, without symmetry, a sign restriction, or an eigenvalue equation. -/
open Topology Set
variable {n : ℕ} {k ε : ℝ}

lemma count_event (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    quantile (scale n) x ≤ k/(1+k) ↔ x ≤ k/scale n := by
  have hb := scale_pos n
  rw [quantile_formula hb.le hx,div_le_div_iff₀ (by positivity) (by positivity),
    le_div_iff₀ hb]
  constructor <;> intro h <;> linarith

lemma count_identity (hk : 0 < k) {x : Vec (n+2)} (hx : x ∈ simplex (n+2)) :
    let N := ((n+2:ℕ):ℝ)
    let m := (high (k/scale n) x).card
    empirical (k/(1+k)) x - k/(1+k) = (1-ratio N k m)/(1+k) := by
  intro N m
  let S := high (k/scale n) x
  have he : (Finset.univ.filter (fun i => quantile (scale n) (x i) ≤ k/(1+k))) = Sᶜ := by
    ext i
    simp [S,high_mem,count_event hk (hx.1 i)]
  have hc : (Sᶜ.card:ℝ)+m = N := by
    rw [add_comm];unfold N;exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin _)
  rw [empirical,he,ratio,show (Sᶜ.card:ℝ) = N-m by linarith]
  have hn : 0 < N := by unfold N;positivity
  change (N-m)/N-k/(1+k) = _
  field_simp
  ring

def deficit (f : L2Simplex (n+2)) :=
  Mk_val (n+2) - ⟪f,A_u (fun _ => 1) f⟫

def shortError (f : L2Simplex (n+2)) (k : ℝ) :=
  1/((n+2:ℕ):ℝ) * ∑ i,residue i ((n+2:ℕ):ℝ) (Mk_val (n+2)) (k/scale n)
    (onSimplex (n+2) f)

lemma energy_full (f : L2Simplex (n+2)) :
    ∑ i,energy i (onSimplex (n+2) f) = ⟪f,A_u (fun _ => 1) f⟫ := by
  rw [inner_A_u_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(trial_ext f).energy_J,one_mul]
  have he : onSimplex (n+2) f =ᵐ[μSimplex (n+2)] (f : Vec (n+2) → ℝ) := by
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    exact indicator_of_mem hx _
  exact integral_congr_ae ((T_congr i he).pow_const 2)

theorem cell_deficit (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : L2Simplex (n+2), ‖f‖ = 1 →
      shortError f k + (1/3) * variance f (k/(1+k)) ≤ deficit f + 5*ε := by
  filter_upwards [bill_penalty hk hε hε1] with n hn
  intro f hf
  let N := ((n+2:ℕ):ℝ)
  let T := Mk_val (n+2)
  let F := onSimplex (n+2) f
  let q := k/(1+k)
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold q; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hN : 0 < N := by unfold N;positivity
  have hT : 0 < T := (M_var_nonneg _).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  have hI : (∫ x,F x^2) = 1 := by
    change I_func _ f = _
    rw [L2Simplex.I_func_eq_norm_sq,hf,one_pow]
  have hF : Trial F := trial_ext f
  have hc := cell_energy hF hN hT hk hn.1
  have hi := bill_int hF hN hT hk
  have hvar := variance_int f hq
  have hv : (∫ x,bill N T k x * F x^2) + 1/3*variance f q ≤ 5*ε := by
    conv_rhs => rw [← mul_one (5*ε),← hI,← integral_const_mul]
    rw [variance,← integral_const_mul,← integral_add hi (hvar.const_mul _)]
    refine integral_mono (hi.add (hvar.const_mul _)) (hF.sq.const_mul _) fun x => ?_
    change bill N T k x * F x^2 + 1/3*(F x^2*(empirical q x-q)^2) ≤ (5*ε)*F x^2
    by_cases hz : F x = 0
    · simp [hz]
    have hx := hF.supp x hz
    have h : bill N T k x + 1/3*(empirical q x-q)^2 ≤ 5*ε := by
      unfold q;rw [count_identity hk hx];exact hn.2 x hx
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (F x))]
  rw [hI,show (∑ i,energy i F) = _ from energy_full f] at hc
  change shortError f k + 1/3*variance f q ≤ T - ⟪f,A_u (fun _ => 1) f⟫ + 5*ε
  change ⟪f,A_u (fun _ => 1) f⟫ - T*1 + shortError f k ≤ _ at hc
  linarith

lemma shortError_nonneg (f : L2Simplex (n+2)) (k : ℝ) : 0 ≤ shortError f k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

lemma variance_nonneg (f : L2Simplex (n+2)) (q : ℝ) : 0 ≤ variance f q :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem near_top_estimate (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : L2Simplex (n+2), ‖f‖ = 1 →
      shortError f k + (1/3) * variance f (k/(1+k)) ≤ deficit f + ε := by
  filter_upwards [cell_deficit hk (lt_min (by positivity : 0 < ε/5) zero_lt_one)
    (min_le_right _ _)] with n hn
  intro f hf
  linarith [hn f hf,min_le_left (ε/5) 1]

end
end MaynardTaoAnalytic.Empirical
