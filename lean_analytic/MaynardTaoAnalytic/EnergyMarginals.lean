module

public import MaynardTaoAnalytic.EnergyEntropy

@[expose] public section

/-! Paper IV, energy shares for bounded positive weights. -/
namespace MaynardTaoAnalytic
open Real Finset
open scoped Classical RealInnerProductSpace

private lemma normalized_l1 {k : ℕ} (x y : Fin k → ℝ) (hy : ∀ i, 0 ≤ y i)
    {X Y : ℝ} (hxsum : ∑ i, x i = X) (hysum : ∑ i, y i = Y) (hX : 0 < X) (hY : 0 < Y) :
    X * ∑ i, |x i/X-y i/Y| ≤ 2 * ∑ i, |x i-y i| := by
  have hpt (i : Fin k) :
      X * |x i/X-y i/Y| ≤ |x i-y i| + |Y-X| * (y i/Y) := by
    rw [← abs_of_pos hX, ← abs_mul, abs_of_pos hX, mul_sub, mul_div_cancel₀ _ hX.ne']
    have he : x i-X*(y i/Y) = (x i-y i) + (Y-X)*(y i/Y) := by field_simp; ring
    rw [he]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (div_nonneg (hy i) hY.le)])
  have h := sum_le_sum (s := univ) (fun i _ => hpt i)
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← sum_div, hysum,
    div_self hY.ne', mul_one, abs_sub_comm Y] at h
  have ha : |X-Y| ≤ ∑ i, |x i-y i| := by
    rw [← hxsum, ← hysum, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  linarith

/-- Paper IV, energy marginal theorem (a), finite error version. When Q ≥ t/2 the
square of the total variation in the energy shares is bounded by a constant
times the trial deficit plus the explicit energyError t, uniformly in k. -/
theorem energy_marginal_bound {k : ℕ} {u : Fin (k+1) → ℝ} {a : ℝ}
    (ha : 0 < a) (hu : ∀ i, a ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    {t : ℝ} (ht : 256 ≤ t) (hm : (∑ i, exp (-t / u i)) = exp (-sieveConstant))
    {F : L2Simplex (k+1)} (hn : ‖F‖ = 1) (hQ : t/2 ≤ ⟪F, A_u u F⟫) :
    let Q := ⟪F, A_u u F⟫
    let b := fun i => exp (sieveConstant - t/u i) / u i
    let R := ∑ i, b i
    (∑ i, |u i * J_func i F / Q - b i/R|)^2 ≤
      64/a^2 * (M_var u - Q + energyError t) := by
  intro Q b R
  have ht0 : 0 < t := by linarith
  have hq : 0 < Q := (half_pos ht0).trans_le hQ
  have hp (i) := ha.trans_le (hu i)
  let x := fun i => u i * J_func i F
  let p := fun i => exp (sieveConstant - t/u i)
  let r := fun i => u i ^ 2 * J_func i F / t
  let m := ∑ i, r i
  have hJ (i : Fin (k+1)) : 0 ≤ J_func i F := by
    unfold J_func; exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hxs : ∑ i, x i = Q := (inner_A_u_self u F).symm
  have hb (i) : 0 < b i := div_pos (exp_pos _) (hp i)
  have hR : 0 < R := sum_pos (fun i _ => hb i) univ_nonempty
  have hmle : m ≤ Q/t := by
    rw [← hxs, sum_div]
    refine sum_le_sum fun i _ => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (hJ i)) ht0.le
    exact pow_le_of_le_one (hp i).le (hu1 i) (by decide)
  let E := M_var u - Q + energyError t
  have hE0 : 0 ≤ E := by
    have hle := inner_A_u_le_M_var u F
    rw [hn, one_pow, mul_one] at hle
    have he : 0 ≤ energyError t := by unfold energyError roundingExcess; dsimp; positivity
    exact add_nonneg (sub_nonneg.mpr hle) he
  have hent : 0 < m ∧ (∑ i, |r i - m*p i|)^2 ≤ 8*m*E := by
    obtain ⟨h1, _, _, _, h2⟩ := energy_relative_entropy hp hu1 ht hm hn hq
    exact ⟨h1,h2⟩
  have hmp := hent.1
  have hscale (i) : a * |x i - t*m*b i| ≤ t * |r i - m*p i| := by
    refine (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)).trans_eq ?_
    rw [← abs_of_pos (hp i), ← abs_mul, ← abs_of_pos ht0, ← abs_mul]
    simp only [abs_of_pos ht0, x, r, b, p]
    congr 1
    have hpi := hp i
    field_simp
  have hsum := sum_le_sum (s := univ) (fun i _ => hscale i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hl := normalized_l1 x (fun i => t*m*b i)
    (fun i => mul_nonneg (by positivity) (hb i).le) hxs
    (Y := t*m*R) (by rw [← Finset.mul_sum]) hq (by positivity)
  have heq (i) : t*m*b i/(t*m*R) = b i/R := by field_simp
  simp_rw [heq] at hl
  let V := ∑ i, |x i/Q - b i/R|
  let D := ∑ i, |r i-m*p i|
  have hv : a*Q*V ≤ 2*t*D := by
    unfold V D; linarith [mul_le_mul_of_nonneg_left hl ha.le]
  have hv0 : 0 ≤ V := by unfold V; positivity
  have hs := pow_le_pow_left₀ (show 0 ≤ a*Q*V by positivity) hv 2
  have hbound : (a*Q*V)^2 ≤ 64*Q^2*E := by
    calc
      _ ≤ (2*t*D)^2 := hs
      _ = 4*t^2*D^2 := by ring
      _ ≤ 4*t^2*(8*m*E) := mul_le_mul_of_nonneg_left hent.2 (by positivity)
      _ ≤ 4*t^2*(8*(Q/t)*E) := by gcongr
      _ = 32*t*Q*E := by field_simp; ring
      _ ≤ _ := by
        have htq : t ≤ 2*Q := by unfold Q; linarith
        linarith [mul_le_mul_of_nonneg_right htq (show 0 ≤ Q*E by positivity)]
  change V^2 ≤ 64/a^2*E
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
  linarith

end MaynardTaoAnalytic
