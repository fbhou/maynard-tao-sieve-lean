module

public import MaynardTaoAnalytic.TupleSlice

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum the frozen-coordinate bounds, then combine them with the
slack estimate. -/
open Finset
variable {n p : ℕ} {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q H : ℝ}

lemma total_mixed (hu : ∀ i,0 ≤ u i) (a : Fin (p+1)) (f : L2Simplex (n+1)) :
    (∑ I : Picks (n+1) p, u (I a)*ab f (A_op (I a) f) (divided I)) ≤ cost p u f := by
  have h₁ (I : Picks (n+1) p) (_ : I ∈ univ) :=
    ((divided_test I).ab_int f (A_op (I a) f)).const_mul (u (I a))
  have h₂ (i : Fin (n+1)) (_ : i ∈ univ) :=
    (((coord_test i).mul (W_test.pow p)).ab_int f (A_op i f)).const_mul (u i)
  simp only [cost,ab,← integral_const_mul]
  rw [← integral_finsetSum _ h₁,← integral_finsetSum _ h₂]
  refine integral_mono_ae (integrable_finsetSum _ h₁) (integrable_finsetSum _ h₂) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
  let g (i : Fin (n+1)) := u i * (x i * |f x * (A_op i f) x|)
  have hg (i) : 0 ≤ g i := mul_nonneg (hu i) (mul_nonneg (hx.1 i) (abs_nonneg _))
  refine le_trans (b:=∑ I : Picks (n+1) p,g (I a)*restSq I x a) ?_ ?_
  · apply sum_le_sum
    intro I _
    unfold g
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (divided_bound I a hx) (abs_nonneg _)) (hu _)) (le_of_eq (by ring))
  · rw [sum_rest]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (z_test.range x hx).1 (z_W x) p) (sum_nonneg fun _ _ => hg _)).trans ?_
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold g;ring)

theorem coordinate_weighted (hu : ∀ i,0 ≤ u i) (he : A_u u f = q • f)
    (hq : q ≤ M_var u) (p : ℕ) :
    M_var u * E f (fun x => z x ^ (p+1)) ≤
      ((p:ℝ)+1)*((M_var u-q)*moment p f + ((p:ℝ)+1)*cost p u f) := by
  have h₁ : ∑ I : Picks (n+1) p,E f (monoSq I) = E f (fun x => z x^(p+1)) := by
    unfold E
    rw [← integral_finsetSum _ (fun I _ => (mono_test I).ev_int f)]
    simp only [← sum_mul,sum_mono]
  have h₂ : ∑ I : Picks (n+1) p,E f (divided I) ≤ moment p f := by
    have hi (I : Picks (n+1) p) (_ : I ∈ univ) := (divided_test I).ev_int f
    unfold moment E
    rw [← integral_finsetSum _ hi]
    refine integral_mono_ae (integrable_finsetSum _ hi) ((W_test.pow p).ev_int f) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_divided_bound p hx) (sq_nonneg _)
  have h₃ := sum_le_sum (s:=univ) (fun a _ => total_mixed (p:=p) hu a f)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h₃
  have h := sum_le_sum (s:=univ) (fun I _ => tuple_loss (p:=p) hu he I)
  rw [← Finset.mul_sum,h₁,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,
    Nat.cast_succ,sum_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq)) h₃) (by positivity))

lemma split_moment (f : L2Simplex n) (p : ℕ) :
    moment (p+1) f ≤ (2:ℝ)^(p+1)*(E f (fun x => slack x ^ (2*(p+1))) +
      E f (fun x => z x^(p+1))) := by
  have h₁ := (slack_test.pow (2*(p+1))).ev_int f
  have h₂ := (z_test.pow (p+1)).ev_int f
  unfold moment E
  rw [← integral_add h₁ h₂,← integral_const_mul]
  refine integral_mono_ae ((W_test.pow _).ev_int _) ((h₁.add h₂).const_mul _) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
  have ht := (z_test.range x hx).1
  have hs : 0 ≤ slack x ^ 2 := sq_nonneg _
  have he : W x ≤ 2*max (slack x^2) (z x) := by
    unfold W; exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm
  have h : W x^(p+1) ≤ 2^(p+1)*((slack x^2)^(p+1)+z x^(p+1)) := by
    refine (pow_le_pow_left₀ (W_test.range x hx).1 he _).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total (slack x^2) (z x) with hl|hl
    · rw [max_eq_right hl]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hl]
      exact le_add_of_nonneg_right (by positivity)
  rw [pow_mul]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))]

def stepConstant (p : ℕ) (H : ℝ) :=
  1 + lip p + (2:ℝ)^(p+1)*(2*(9+H) + 2*lip p + ((p:ℝ)+1) + ((p:ℝ)+1)^2)

lemma step_nonneg (p : ℕ) (hh : 0 ≤ H) : 1 ≤ stepConstant p H := by
  have h := lip_pos p
  unfold stepConstant;linarith [show 0 ≤ (2:ℝ)^(p+1)*(2*(9+H)+2*lip p+
      ((p:ℝ)+1)+((p:ℝ)+1)^2) by positivity]

lemma joint_weighted (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (he : A_u u f = q • f) (hq : q ≤ M_var u) (hm : 2 ≤ M_var u)
    (hs : ∑ i,weightMass (M_var u+1) (u i) ≤ 100)
    (hH : 0 ≤ H) (hd : M_var u - q ≤ H) (p : ℕ) :
    M_var u * moment (p+1) f ≤ stepConstant p H *
      ((M_var u-q)*moment p f + slackMix p f + cost p u f) := by
  let A := slackMix p f
  let B := cost p u f
  let C := (M_var u-q)*moment p f
  have ha : 0 ≤ A := slackMix_pos _ _
  have hb : 0 ≤ B := cost_pos hu _ _
  have hc : 0 ≤ C := mul_nonneg (sub_nonneg.mpr hq) (moment_pos _ _)
  let d := (p:ℝ)+1
  have hd0 : 0 ≤ d := by unfold d; positivity
  let k := (2:ℝ)^(p+1)
  have hk : 0 ≤ k := by unfold k; positivity
  have hx := slack_weighted hu hu1 he hm hs hH hd p
  have hy := coordinate_weighted hu he hq p
  have h₁ : M_var u * moment (p+1) f ≤ k*(2*(9+H)*A+2*lip p*B+d*(C+d*B)) := by
    have h := mul_le_mul_of_nonneg_left (split_moment f p) (M_var_nonneg u)
    exact h.trans (by rw [mul_left_comm,mul_add (M_var u)];exact
      mul_le_mul_of_nonneg_left (add_le_add hx hy) hk)
  have hl := lip_pos p
  refine h₁.trans ?_
  have hlow : 0 ≤ (2*(9+H))*(C+B) + 2*lip p*(C+A) + d*(A+B) + d^2*(C+A) := by positivity
  change _ ≤ (1+lip p+k*(2*(9+H)+2*lip p+d+d^2))*(C+A+B)
  linarith [mul_nonneg hk hlow,mul_nonneg (show 0 ≤ 1+lip p by positivity)
    (show 0 ≤ C+A+B by positivity)]

end
end MaynardTaoAnalytic.Moments
