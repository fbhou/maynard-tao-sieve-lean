module

public import MaynardTaoAnalytic.MomentForms

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The fiber-square bound and the slack part of the induction. -/
open Finset
variable {n : ℕ} {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q H : ℝ}

lemma length_identity {h : Vec (n+1) → ℝ} {i : Fin (n+1)} (hh : Test h) (hc : Fixed i h)
    (f : L2Simplex (n+1)) :
    E (A_op i f) h = mix f (A_op i f) (fun x => len i x * h x) := by
  have hlen : A_op i (A_op i f) = (len_test i).act (A_op i f) := by
    rw [fiber_twice,slackVector]
    let g := A_op i f
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (g-groupAxis univ g) (axis i g),
      Lp.coeFn_sub g (groupAxis univ g),groupAxis_ae univ g,axis_ae i g,
      (len_test i).ae g] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,Pi.add_apply,h₂,Pi.sub_apply,h₃,h₄,h₅,len_eq,slack]
    ring
  have he : ⟪A_op i (hh.act f), A_op i f⟫ = ⟪hh.act f,A_op i (A_op i f)⟫ :=
    A_op_isSymmetric i _ _
  rw [← hh.diag,← hh.comm hc,he,hlen,L2.inner_def,mix]
  apply integral_congr_ae
  filter_upwards [hh.ae f,(len_test i).ae (A_op i f)] with x h₁ h₂
  rw [Real.inner_apply,h₁,h₂];ring

lemma output_bound (hu : ∀ i,0 ≤ u i) (he : A_u u f = q • f) (hq : q ≤ M_var u) (p : ℕ) :
    output p u f ≤ M_var u * slackMix p f + lip p * cost p u f := by
  have hi (i : Fin (n+1)) :
      moment p (A_op i f) ≤ mix f (A_op i f) (fun x => slack x * W x^p) +
        lip p * ab f (A_op i f) (fun x => x i * W x^p) := by
    let g := A_op i f
    have hl : moment p g ≤ E g (fun x => Ws i x^p) :=
      (W_test.pow p).mono g ((Ws_test i).pow p) (fun x hx =>
        pow_le_pow_left₀ (W_test.range x hx).1 (Ws_compare i hx).1 _)
    refine hl.trans ?_
    unfold g
    rw [length_identity ((Ws_test i).pow p) ((Ws_fixed i).pow p)]
    have h₁ := ((len_test i).mul ((Ws_test i).pow p)).mix_int f g
    have h₂ := (slack_test.mul (W_test.pow p)).mix_int f g
    have h₃ := ((coord_test i).mul (W_test.pow p)).ab_int f g
    rw [mix,mix,ab,← integral_const_mul,← integral_add h₂ (h₃.const_mul _)]
    refine integral_mono_ae h₁ (h₂.add (h₃.const_mul _)) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    obtain ⟨h₀,h₄⟩ := length_slope i p hx
    have h₅ := mul_le_mul_of_nonneg_left (le_abs_self (f x*g x)) h₀
    change len i x * Ws i x ^ p * (f x*g x) ≤
      slack x * W x^p * (f x*g x) + lip p*(x i * W x^p * |f x*g x|)
    linarith [mul_le_mul_of_nonneg_right h₄ (abs_nonneg (f x*g x))]
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hu i))
  simp only [mul_add,sum_add_distrib,mul_left_comm (u _) (lip p)] at h
  rw [← Finset.mul_sum] at h
  rw [test_eq he (slack_test.mul (W_test.pow p))] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hq (slackMix_pos p f)) _)

theorem slack_weighted (hu : ∀ i,0 ≤ u i) (hu1 : ∀ i,u i ≤ 1)
    (he : A_u u f = q • f) (hm : 2 ≤ M_var u)
    (hs : ∑ i,weightMass (M_var u+1) (u i) ≤ 100)
    (hH : 0 ≤ H) (hd : M_var u - q ≤ H) (p : ℕ) :
    M_var u * E f (fun x => slack x ^ (2*(p+1))) ≤
      2*(9+H) * slackMix p f + 2*lip p * cost p u f := by
  let j := 2*p+1
  let ht := slack_test (n:=n+1) |>.pow j
  let g := ht.sqrt.act f
  have hsl : slackMass g = E f (fun x => slack x^(2*(p+1))) := by
    rw [slackMass,E]
    apply integral_congr_ae
    filter_upwards [ht.sqrt.ae f,ae_restrict_mem (simplex_measurableSet _)] with x hx hh
    change slack x * (ht.sqrt.act f x)^2 = _
    rw [hx,mul_pow,Real.sq_sqrt (ht.range x hh).1,← mul_assoc,← pow_succ']
    rw [show 2*(p+1) = j+1 by unfold j;omega]
  have hg : ‖g‖^2 = E f (fun x => slack x^j) := ht.sqrt_norm f
  have hloc : q * E f (fun x => slack x^j) - ⟪g,A_u u g⟫ ≤ lip p * cost p u f := by
    have h := eigen_localize he hu ht.sqrt (fun i => (coord_test i).mul (W_test.pow p))
      (B:=lip p) (fun i => ⟨_,((len_test i).pow j).sqrt,((len_fixed i).pow j).sqrt,
        fun _ hx => slack_slope i p hx⟩)
    rw [← ht.sqrt.norm f,ht.sqrt_norm] at h
    exact h
  have hle : E f (fun x => slack x^j) ≤ slackMix p f := by
    apply ht.mono f (slack_test.mul (W_test.pow p))
    intro x hx
    unfold j
    rw [pow_succ',pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (sq_slack x) p)
      (slack_test.range x hx).1
  have hupp := slack_upper hm hu hu1 hs g
  have hpos := slackMass_nonneg g
  rw [hg] at hupp
  rw [← hsl]
  linarith [mul_le_mul_of_nonneg_right hd (ht.pos f),
    mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 9+H)]

end
end MaynardTaoAnalytic.Moments
