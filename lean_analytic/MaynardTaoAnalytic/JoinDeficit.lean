module

public import MaynardTaoAnalytic.CliqueJoin

@[expose] public section

/-! Clique joins with independence number at most two. The effective
size also controls the cases of a bounded or empty clique prefix. -/
namespace MaynardTaoAnalytic
open Real Filter Finset Topology
open scoped Classical
noncomputable section

def joinDeficit (r s h : ℕ) := Mk_val (r+s) - M_var_any (halfJoin r h)
def joinMain (r s h : ℕ) := log (((r:ℝ)+s) / effectiveSize r h)

variable {r s h : ℕ → ℕ}

theorem effectiveSize_tendsto (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop) :
    Tendsto (fun n => effectiveSize (r n) (h n)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hd' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hd
  filter_upwards [hd'.eventually (eventually_ge_atTop (B+B^2))] with n hn
  change B+B^2 ≤ ((r n+s n:ℕ):ℝ) at hn
  rw [Nat.cast_add] at hn
  obtain ⟨h₁,h₂⟩ := effectiveSize_spec (r n) (h n)
  have ha := (Nat.cast_nonneg _).trans h₁
  have hc : 1 ≤ exp (-sieveConstant) := one_le_exp_iff.mpr (neg_nonneg.mpr sieveConstant_spec.1.2)
  have hh : (s n:ℝ) ≤ exp (-sieveConstant)*h n :=
    (Nat.cast_le.mpr (hs n)).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hc)
  by_contra! he
  linarith [pow_le_pow_left₀ ha he.le 2, mul_nonneg (Nat.cast_nonneg (r n)) ha]

theorem join_deficit_additive (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop) :
    Tendsto (fun n => joinDeficit (r n) (s n) (h n) - joinMain (r n) (s n) (h n))
      atTop (𝓝 0) := by
  let a n := effectiveSize (r n) (h n)
  have ha : Tendsto a atTop atTop := effectiveSize_tendsto hs hd
  let t n := sieveConstant + log (a n)
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp ha)
  have hl : Tendsto (fun n => M_var_any (halfJoin (r n) (h n)) - t n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ht.eventually (uniform_implicit_formula hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact hn _ _ (fun i => (halfJoin_range i).1) (fun i => (halfJoin_range i).2)
      (halfJoin_root _ (hh n))
  have he := ((sieveConstant_spec.2.1.comp hd).sub_const sieveConstant).sub hl
  rw [sub_self,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0),ha.eventually (eventually_gt_atTop 0)]
    with n hn ha'
  simp only [Function.comp_apply,joinDeficit,joinMain,t,Nat.cast_add]
  rw [log_div (by exact_mod_cast (show r n+s n ≠ 0 from hn.ne')) ha'.ne']
  unfold a; ring

theorem join_order_negligible (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hd : Tendsto (fun n => r n+s n) atTop atTop) :
    Tendsto (fun n => (h n:ℝ) / ((r n:ℝ)+s n)^2) atTop (𝓝 0) := by
  let d n := r n+s n
  have hd' : Tendsto (fun n => (d n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hl : Tendsto (fun n => log (d n) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_log_atTop.comp hd')
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hl)
  filter_upwards [hd'.eventually (eventually_gt_atTop (exp 1)),
    hl.eventually (eventually_gt_atTop 0)] with n hn hln
  have hds : s n ≤ d n := Nat.le_add_left _ _
  have hb := join_shearer (hG n) (hi n) (hc n) hds hn
  have hp : 0 < (d n:ℝ) := (exp_pos _).trans hn
  rw [← Nat.cast_add]
  change (h n:ℝ)/(d n:ℝ)^2 ≤ 1/(log (d n)-1)
  rw [div_le_div_iff₀ (by positivity) hln]
  have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hds)
    (div_nonneg hp.le hln.le))
  have he := hb.trans hh
  rw [← mul_div_assoc,le_div_iff₀ hln] at he
  linarith

theorem effectiveSize_ratio {p : ℝ}
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hr : Tendsto (fun n => (r n:ℝ)/((r n:ℝ)+s n)) atTop (𝓝 p))
    (hh : Tendsto (fun n => (h n:ℝ) / ((r n:ℝ)+s n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => effectiveSize (r n) (h n) / ((r n:ℝ)+s n)) atTop (𝓝 p) := by
  have hp : 0 ≤ p := le_of_tendsto_of_tendsto tendsto_const_nhds hr
    (Eventually.of_forall fun _ => by positivity)
  have hl := (hr.add (Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hr.pow 2).add (hh.const_mul (4*exp (-sieveConstant)))))).div_const 2
  rw [mul_zero,add_zero,Real.sqrt_sq hp,add_self_div_two] at hl
  refine hl.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  have hpos : 0 < (r n:ℝ)+s n := by exact_mod_cast hn
  simp only [Function.comp_apply,effectiveSize]
  rw [div_pow,← mul_div_assoc, ← add_div, Real.sqrt_div (by positivity),Real.sqrt_sq hpos.le]
  ring

theorem join_deficit_limit {p : ℝ} (hp : 0 < p)
    (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hr : Tendsto (fun n => (r n:ℝ)/((r n:ℝ)+s n)) atTop (𝓝 p)) :
    Tendsto (fun n => joinDeficit (r n) (s n) (h n)) atTop (𝓝 (-log p)) := by
  have h := (effectiveSize_ratio hd hr (join_order_negligible G hG hi hc hd)).log hp.ne'
  have hl := (join_deficit_additive hh hs hd).sub h
  rw [zero_sub] at hl
  exact hl.congr fun n => by rw [joinMain,← inv_div,log_inv]; ring

theorem join_deficit_diverges
    (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hr : Tendsto (fun n => (r n:ℝ)/((r n:ℝ)+s n)) atTop (𝓝 0)) :
    Tendsto (fun n => joinDeficit (r n) (s n) (h n)) atTop atTop := by
  have h := effectiveSize_ratio hd hr (join_order_negligible G hG hi hc hd)
  have ht := tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h,by
    filter_upwards [hd.eventually (eventually_gt_atTop 0),
      (effectiveSize_tendsto hs hd).eventually (eventually_gt_atTop 0)] with n hn ha
    have hpos : 0 < (r n:ℝ)+s n := by exact_mod_cast hn
    exact div_pos ha hpos⟩)
  have hl := (tendsto_neg_atBot_atTop.comp ht).atTop_add (join_deficit_additive hh hs hd)
  exact hl.congr fun n => by simp only [Function.comp_apply];rw [joinMain,← inv_div,log_inv];ring

end
end MaynardTaoAnalytic
