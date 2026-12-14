module

public import MaynardTaoAnalytic.EnergyMarginals

@[expose] public section

/-! Paper IV, critical energy share for two growing weight classes.
The two groups may occupy arbitrary subsets of the coordinate indices. -/
namespace MaynardTaoAnalytic
open Real Set Filter Topology Finset
open scoped Classical RealInnerProductSpace

private lemma grouped_sum {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℝ)
    {x y : ℝ} (hx : ∀ i ∈ S, f i = x) (hy : ∀ i ∉ S, f i = y) :
    (∑ i, f i) = (S.card:ℝ)*x + (Sᶜ.card:ℝ)*y := by
  rw [← Finset.sum_add_sum_compl S, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← sum_const, ← sum_const]
  exact congrArg₂ (· + ·) (sum_congr rfl hx) (sum_congr rfl fun i hi => hy i (mem_compl.mp hi))

private lemma mass_in_log_coordinates {b : ℝ} {n : ℕ} (hn : 0 < n) (s : ℝ) :
    exp (-s/b) / ((n:ℝ)^b⁻¹) = exp (-(log n+s)/b) := by
  rw [rpow_def_of_pos (by positivity : (0:ℝ) < n), ← exp_sub]; congr 1; ring

private lemma root_converges {b D z : ℝ} (hb : 0 < b) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    {d t : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 D))
    (ht : ∀ᶠ n in atTop, transitionMass b (d n) (t n) = exp (-sieveConstant)) :
    Tendsto t atTop (𝓝 z) := by
  have h (s : ℝ) : Tendsto (fun n => transitionMass b (d n) s) atTop (𝓝 (transitionMass b D s)) :=
    (hd.mul_const (exp (-s/b))).const_add (exp (-s))
  rw [tendsto_order]
  constructor
  · intro s hs
    have hs' := transitionMass_strictAnti hb hD hs
    rw [hz] at hs'
    filter_upwards [ht, hd.eventually (lt_mem_nhds hD), (h s).eventually (lt_mem_nhds hs')]
      with n hn hn' hsn
    exact (transitionMass_strictAnti hb hn').lt_iff_gt.mp (hn.trans_lt hsn)
  · intro s hs
    have hs' := transitionMass_strictAnti hb hD hs
    rw [hz] at hs'
    filter_upwards [ht, hd.eventually (lt_mem_nhds hD), (h s).eventually (gt_mem_nhds hs')]
      with n hn hn' hsn
    exact (transitionMass_strictAnti hb hn').lt_iff_gt.mp (hsn.trans_eq hn.symm)

private lemma sum_error {k : ℕ} (S : Finset (Fin k)) (x y : Fin k → ℝ) :
    |(∑ i ∈ S, x i) - ∑ i ∈ S, y i| ≤ ∑ i, |x i-y i| := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _))

/-- The energy of the b-weighted coordinates, as a fraction of the trial's
total energy, tends to the critical share in Theorem 1.2(c). -/
theorem critical_energy_share {b D z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    {k : ℕ → ℕ} (S : ∀ n, Finset (Fin (k n + 1))) (hcard : ∀ n, ((S n)ᶜ).card = n)
    (hd : Tendsto (fun n => ((S n).card:ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D))
    (u : ∀ n, Fin (k n + 1) → ℝ)
    (hu : ∀ n i, u n i = if i ∈ S n then b else 1)
    (F : ∀ n, L2Simplex (k n + 1)) (hn : ∀ n, ‖F n‖ = 1)
    (hne : Tendsto (fun n => M_var (u n) - ⟪F n, A_u (u n) (F n)⟫) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ S n, u n i * J_func i (F n)) / ⟪F n, A_u (u n) (F n)⟫)
      atTop (𝓝 ((D * exp (-z/b) / b) / (exp (-z) + D * exp (-z/b) / b))) := by
  have hl (n i) : b ≤ u n i := by rw [hu]; split <;> first | exact hb1 | exact le_rfl
  have hu0 (n i) := hb.trans_le (hl n i)
  have hu1 (n i) : u n i ≤ 1 := by rw [hu]; split <;> first | exact hb1 | exact le_rfl
  choose τ hτ using fun n => (implicit_root_exists_unique (hu0 n) sieveConstant).exists
  let d := fun n => ((S n).card:ℝ) / (n:ℝ)^b⁻¹
  let t := fun n => τ n - log n
  have hA (n : ℕ) (hn' : 0 < n) : (n:ℝ) * exp (-(τ n)) = exp (-(t n)) := by
    conv_lhs => lhs; rw [← Real.exp_log (by positivity : (0:ℝ) < n)]
    rw [← exp_add]; unfold t; congr 1; ring
  have hB (n : ℕ) (hn' : 0 < n) :
      ((S n).card:ℝ)*exp (-(τ n)/b) = d n * exp (-(t n)/b) := by
    have he := mass_in_log_coordinates (b := b) hn' (t n)
    rw [show log n + t n = τ n by unfold t; ring] at he
    rw [← he]; unfold d; ring
  have ht : Tendsto t atTop (𝓝 z) := by
    refine root_converges hb hD hz hd ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
    have he := hτ n
    rw [grouped_sum (S n) _ (x := exp (-(τ n)/b)) (y := exp (-(τ n)))
      (fun i hi => by rw [hu, ite_eq_left hi]) (fun i hi => by rw [hu, ite_eq_right hi, div_one]),
      hcard, hA n hn', hB n hn', add_comm] at he
    exact he
  have htop : Tendsto τ atTop atTop := by
    refine ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add ht).congr fun n => ?_
    simp only [Function.comp_apply, t]; ring
  let Q n := ⟪F n, A_u (u n) (F n)⟫
  let p (n : ℕ) := fun i => exp (sieveConstant - τ n/u n i) / u n i
  let R n := ∑ i, p n i
  let x (n : ℕ) := fun i => u n i * J_func i (F n) / Q n
  let y (n : ℕ) := fun i => p n i / R n
  have hbound : ∀ᶠ n in atTop, τ n/2 ≤ Q n := by
    filter_upwards [htop.eventually (eventually_ge_atTop 256),
      hne.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n ht' hdef
    have hlow : τ n - exp (-(τ n)/4) ≤ M_var (u n) :=
      (implicit_two_sided (hu0 n) (hu1 n) ht' (hτ n)).1
    unfold Q; linarith [exp_le_one_iff.mpr (show -(τ n)/4 ≤ 0 by linarith)]
  have herr : Tendsto (fun n => (∑ i ∈ S n, x n i) - ∑ i ∈ S n, y n i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have he := (hne.add (energyError_tendsto.comp htop)).const_mul (64/b^2)
    rw [add_zero, mul_zero] at he
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp he
    rw [Real.sqrt_zero] at hsq
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsq
    filter_upwards [htop.eventually (eventually_ge_atTop 256), hbound] with n ht' hq
    rw [Real.norm_eq_abs]
    refine (sum_error (S n) (x n) (y n)).trans ?_
    exact Real.le_sqrt_of_sq_le (energy_marginal_bound hb (hl n) (hu1 n) ht' (hτ n) (hn n) hq)
  have hy : Tendsto (fun n => ∑ i ∈ S n, y n i) atTop
      (𝓝 ((D * exp (-z/b) / b) / (exp (-z) + D * exp (-z/b) / b))) := by
    have ha := (Real.continuous_exp.tendsto _).comp ht.neg
    have hβ := (hd.mul ((Real.continuous_exp.tendsto _).comp (ht.neg.div_const b))).div_const b
    have hne' : exp (-z) + D * exp (-z/b) / b ≠ 0 := by positivity
    refine (hβ.div (ha.add hβ) hne').congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
    have h₁ (i) (hi : i ∈ S n) : p n i = exp sieveConstant * exp (-(τ n)/b) / b := by
      unfold p; rw [hu, ite_eq_left hi, ← exp_add, neg_div, sub_eq_add_neg]
    have h₂ (i) (hi : i ∉ S n) : p n i = exp sieveConstant * exp (-(τ n)) := by
      unfold p; rw [hu, ite_eq_right hi, div_one, div_one, ← exp_add, sub_eq_add_neg]
    have hnum : ∑ i ∈ S n, p n i = exp sieveConstant * (d n * exp (-(t n)/b) / b) := by
      rw [sum_congr rfl h₁, sum_const, nsmul_eq_mul, ← hB n hn']; ring
    have hden : R n = exp sieveConstant * (exp (-(t n)) + d n * exp (-(t n)/b) / b) := by
      unfold R
      rw [grouped_sum (S n) _ h₁ h₂, hcard, ← hB n hn', ← hA n hn']; ring
    simp only [Function.comp_apply]
    unfold y
    rw [← sum_div, hnum, hden, mul_div_mul_left _ _ (exp_pos _).ne']
    rfl
  have h := herr.add hy
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [sub_add_cancel]
  unfold x Q; rw [sum_div]

end MaynardTaoAnalytic
