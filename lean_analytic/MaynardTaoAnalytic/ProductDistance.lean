module

public import MaynardTaoAnalytic.QuantileShape

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The exact quantile profile approximates the positive unweighted top
vector uniformly over the choice of coordinate. -/
open Set Topology
variable {n : ℕ} {N T m : ℝ} {f : L2Simplex (n+2)}

lemma prod_mix (hn : 0 < N) (ht : 0 < T) (i : Fin (n+2)) (f : L2Simplex (n+2)) :
    Integrable (fun x => onSimplex (n+2) f x * productTrial N T i f x) volume := by
  have he : (fun x => onSimplex (n+2) f x * productTrial N T i f x) =
      (simplex (n+2)).indicator (fun x => f x * productTrial N T i f x) := by
    ext x;by_cases hx : x ∈ simplex (n+2) <;> simp [onSimplex,hx]
  rw [he,integrable_indicator_iff (simplex_measurableSet _)]
  refine (Lp.memLp f).integrable_mul ((Lp.memLp (A_op i f)).const_mul N |>.mono ?_ ?_)
  · refine AEStronglyMeasurable.congr ?_ (product_on hn ht i f).symm
    exact ((measurable_const.mul (Lp.stronglyMeasurable _).measurable).div
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [product_on hn ht i f,ae_restrict_mem (simplex_measurableSet _)] with x h hx
    have hi := hx.1 i
    have hd : 1 ≤ 1+N*T*x i := le_add_of_nonneg_right (by positivity)
    simp only [h,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le hd)]
    exact div_le_self (abs_nonneg _) hd

lemma product_ineq (hn : 0 < N) (hm : 0 ≤ m) (ht : m < T) (hd : N*(T-m) ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    (N*(T-m)*(m/T)) / denom T m x ≤ N/(1+N*T*x) := by
  have ht' := hm.trans_lt ht
  have hp := (sub_pos.mpr ht).trans_le (denom_lower hm hx)
  have ha := mul_le_mul_of_nonneg_right hd (show 0 ≤ T*m*x by positivity)
  have hb := sq_nonneg (T-m)
  field_simp
  unfold denom
  linarith

theorem product_overlap (hn : 0 < N) (hm0 : 0 ≤ m) (ht : m < T) (hd : N*(T-m) ≤ 1)
    (he : A_u (fun _ => 1) f = T • f) (hm : m = Mk_val (n+1)) (hf : ‖f‖ = 1)
    (hs : ∀ σ,permL2 σ f = f) (hp : 0 ≤ᵐ[μSimplex (n+2)] (f : Vec (n+2) → ℝ)) (i : Fin (n+2)) :
    N*(T-m)*(m/T) ≤ ∫ x, onSimplex (n+2) f x * productTrial N T i f x := by
  let r := N*(T-m)*(m/T)
  have ht0 := hm0.trans_lt ht
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr ht.le)) (by positivity)
  have h := section_correlation he hm hm0 ht
  dsimp only at h
  rw [correlation_perm hs i,hf,one_pow] at h
  refine le_trans (b := r * ∫ x in simplex (n+2), f x*(A_op i f x/denom T m (x i)))
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h hr) ?_
  rw [← integral_const_mul,← integral_indicator (simplex_measurableSet _)]
  have h₁ := (ae_restrict_iff' (simplex_measurableSet _)).mp hp
  have h₂ := (ae_restrict_iff' (simplex_measurableSet _)).mp (A_op_nonneg_of_nonneg i hp)
  refine integral_mono_of_nonneg ?_ (prod_mix hn ht0 i f) ?_
  · filter_upwards [h₁,h₂] with x hx hy
    by_cases hi : x ∈ simplex (n+2)
    · rw [indicator_of_mem hi]
      have hd0 := (sub_pos.mpr ht).trans_le (denom_lower hm0 (hi.1 i))
      exact mul_nonneg hr (mul_nonneg (hx hi) (div_nonneg (hy hi) hd0.le))
    rw [indicator_of_notMem hi];exact le_rfl
  filter_upwards [h₁,h₂,(ae_restrict_iff' (simplex_measurableSet _)).mp (product_on hn ht0 i f)]
    with x hx hy hz
  by_cases hi : x ∈ simplex (n+2)
  · rw [indicator_of_mem hi,onSimplex,indicator_of_mem hi,hz hi]
    have ht' : 0 ≤ f x*A_op i f x := mul_nonneg (hx hi) (hy hi)
    have hb := mul_le_mul_of_nonneg_right (product_ineq hn hm0 ht hd (hi.1 i)) ht'
    unfold r
    simp only [div_eq_mul_inv] at hb ⊢
    linarith
  simp [hi,onSimplex]

theorem product_distance (hn : N = ((n+2:ℕ):ℝ)) (hm0 : 0 ≤ m) (ht : m < T)
    (hd : N*(T-m) ≤ 1) (he : A_u (fun _ => 1) f = T • f)
    (hm : m = Mk_val (n+1)) (hf : ‖f‖ = 1) (hs : ∀ σ,permL2 σ f = f)
    (hp : 0 ≤ᵐ[μSimplex (n+2)] (f : Vec (n+2) → ℝ)) (i : Fin (n+2)) :
    (∫ x, (onSimplex (n+2) f x - productTrial N T i f x)^2) ≤ 2*(1-N*(T-m)*(m/T)) := by
  have hn0 : 0 < N := by rw [hn];positivity
  have ht0 := hm0.trans_lt ht
  have h₁ := L2Simplex.integrable_sq_onSimplex f
  have hj := symmetric_energy he hf hs i
  rw [← hn] at hj
  obtain ⟨h₂,hI⟩ := product_sq i f hn0 ht0 hj
  have h₃ := prod_mix hn0 ht0 i f
  have hi : Integrable (fun x => (onSimplex (n+2) f x)^2 + (productTrial N T i f x)^2) volume :=
    h₁.add h₂
  conv_lhs => enter [2,x];rw [show ∀ a b : ℝ, (a-b)^2 = a^2+b^2-2*(a*b) by intros;ring]
  rw [integral_sub hi (h₃.const_mul 2),integral_add h₁ h₂,integral_const_mul,hI,
    show (∫ x,(onSimplex (n+2) f x)^2) = 1 by
      change I_func _ f = 1;rw [L2Simplex.I_func_eq_norm_sq,hf,one_pow]]
  linarith [product_overlap hn0 hm0 ht hd he hm hf hs hp i]

end
end MaynardTaoAnalytic.Fock
