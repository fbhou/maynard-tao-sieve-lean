module

public import MaynardTaoAnalytic.EqualTail

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sharp first-order limits for polynomially separated classes.
The smaller class may have a fixed count. -/
open Topology
variable {r h : ℕ → ℕ} {b α β X : ℝ}

lemma positive_numerator {x y : ℝ} (h : 0 < x/y) (hy : 0 ≤ y) : 0 < x := by
  by_contra! hx; exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hx hy)) h

lemma power_log (hx : 0 < X)
    (hh : Tendsto (fun n => (h n:ℝ)/(n:ℝ)^β) atTop (𝓝 X)) :
    Tendsto (fun n => log (h n) - β*log n) atTop (𝓝 (log X)) := by
  refine (hh.log hx.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0,hh.eventually (Ioi_mem_nhds hx)] with n hn hp
  have hn' : 0 < (n:ℝ) := by positivity
  have hp' : 0 < (h n:ℝ) :=
    positive_numerator hp (Real.rpow_nonneg hn'.le _)
  rw [Real.log_div hp'.ne' (by positivity),Real.log_rpow hn']

lemma mass_scaled (hb : 0 < b) (hr : Tendsto r atTop atTop)
    (hr' : Tendsto (fun n => log (r n) - α*log n) atTop (𝓝 0))
    (hh : Tendsto (fun n => (h n:ℝ)/(n:ℝ)^β) atTop (𝓝 X)) :
    Tendsto (fun n => classMass b (r n) (h n)*(n:ℝ)^(α/b-β))
      atTop (𝓝 (X*exp (-sieveConstant/b))) := by
  have ht := (sieveConstant_spec.2.1.comp hr).add hr'
  rw [add_zero] at ht
  refine (hh.mul ((ht.neg.div_const b).rexp)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [Function.comp_apply,Real.rpow_def_of_pos hn',classMass]
  rw [div_eq_mul_inv,← exp_neg,mul_assoc,← exp_add,mul_assoc,← exp_add]
  congr 2
  field_simp;ring

theorem power_family (hb : 0 < b) (hex : β < α/b)
    (hr : Tendsto r atTop atTop)
    (hr' : Tendsto (fun n => log (r n) - α*log n) atTop (𝓝 0))
    (hx : 0 < X) (hh : Tendsto (fun n => (h n:ℝ)/(n:ℝ)^β) atTop (𝓝 X)) :
    Tendsto (fun n => (twoClassM b (r n) (h n)-Mk_val (r n))*(n:ℝ)^(α/b-β))
      atTop (𝓝 (X*exp (sieveConstant*(1-1/b)))) := by
  have hm := mass_scaled hb hr hr' hh
  have hp : ∀ᶠ n in atTop,0 < h n := by
    filter_upwards [hh.eventually (Ioi_mem_nhds hx)] with n hn
    exact Nat.cast_pos (α:=ℝ) |>.mp
      (positive_numerator hn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hq : Tendsto (fun n => log (r n)/log n) atTop (𝓝 α) := by
    have hz := (hr'.div_atTop log_grows).add_const α
    rw [zero_add] at hz
    refine hz.congr' ?_
    filter_upwards [log_grows.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < log n at hn
    field_simp;ring
  have hs : Tendsto (fun n => classMass b (r n) (h n)*(log (r n))^4) atTop (𝓝 0) := by
    have hh' := (hm.mul (hq.pow 4)).mul (log_pow_decay (sub_pos.mpr hex))
    rw [mul_zero] at hh'
    refine hh'.congr' ?_
    filter_upwards [log_grows.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hn'
    change 0 < log n at hn
    have hpow : 0 < (n:ℝ)^(α/b-β) := by positivity
    field_simp
  have he := (equal_ratio hb hr hp hs).mul hm
  rw [mul_left_comm,← exp_add,show sieveConstant + -sieveConstant/b =
    sieveConstant*(1-1/b) by ring] at he
  refine he.congr' ?_
  filter_upwards [hp] with n hn
  have h₀ : 0 < classMass b (r n) (h n) := by unfold classMass;positivity
  field_simp

end
end MaynardTaoAnalytic.Relative

