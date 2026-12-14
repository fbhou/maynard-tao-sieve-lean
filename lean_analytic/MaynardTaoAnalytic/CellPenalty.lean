module

public import MaynardTaoAnalytic.CellEnergy

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform logarithmic penalty for the wrong threshold count. -/
variable {ε z y a m k : ℝ}

lemma root_log_loss (hy : 0 < y) : 1-y+log y ≤ -(1-√y)^2 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hy)
  rw [Real.log_sqrt hy.le] at h
  linarith [Real.sq_sqrt hy.le]

lemma scaled_loss (hk : 0 < k) (hy : 0 < y) (hy1 : y ≤ 1+k) :
    1-y+log y ≤ -(3/8)*((1-y)/(1+k))^2 := by
  have h₀ := Real.sq_sqrt hy.le
  have hs := Real.sqrt_pos_of_pos hy
  have hh := root_log_loss hs
  rw [Real.log_sqrt hy.le] at hh
  have h₁ : (1+√y)^2 ≤ 4*(1+k) := by nlinarith [sq_nonneg (1-√y)]
  have h₂ : (1+√(√y))^2 ≤ 4*(1+k) := by
    have h' : √y ≤ 1+k := by nlinarith
    nlinarith [sq_nonneg (1-√(√y)),Real.sq_sqrt hs.le]
  have h₃ : (1-y)^2 ≤ 4*(1+k)*(1-√y)^2 := by
    rw [show (1-y)^2 = (1+√y)^2*(1-√y)^2 by
      rw [← mul_pow,show (1+√y)*(1-√y)=1-y by linarith]]
    exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  have h₄ : (1-√y)^2 ≤ 4*(1+k)*(1-√(√y))^2 := by
    rw [show (1-√y)^2 = (1+√(√y))^2*(1-√(√y))^2 by
      rw [← mul_pow,show (1+√(√y))*(1-√(√y))=1-√y by linarith [Real.sq_sqrt hs.le]]]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  have h₅ : ((1-y)/(1+k))^2 ≤ 4*(1-√y)^2 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show 1+k ≤ (1+k)^2 by nlinarith) (sq_nonneg (1-√y))]
  have h₆ : ((1-y)/(1+k))^2 ≤ 16*(1-√(√y))^2 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+k by positivity)]
  linarith

lemma count_penalty (hε : 0 < ε) (hε1 : ε ≤ 1) (hk : 0 < k)
    (hzy : 0 ≤ y-z) (hz : y-z ≤ ε) (hy : 0 < y) (hy1 : y ≤ 1+k)
    (ha : 8/9 ≤ a) (ha' : a ≤ 2) (he : |1-a| * (1+k) ≤ ε)
    (hm : m ≤ log y + ε) :
    1-z + m*a + (1/3)*((1-z)/(1+k))^2 ≤ 5*ε := by
  have h₀ : 0 ≤ a := by linarith
  have h₁ : (1-a)*(1-y) ≤ ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)).trans he
  have h₂ : ((1-z)/(1+k))^2 ≤ ((1-y)/(1+k))^2 + 3*ε := by
    rw [div_pow,div_pow,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    have h₃ := mul_nonneg hy.le hzy
    have h₄ : (y-z)^2 ≤ ε := by nlinarith
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ (1+k)^2 from one_le_pow₀ (by linarith)) hε.le]
  linarith [mul_le_mul_of_nonneg_right hm h₀,mul_le_mul_of_nonneg_left (scaled_loss hk hy hy1) h₀,
    mul_le_mul_of_nonneg_right ha (sq_nonneg ((1-y)/(1+k))),mul_le_mul_of_nonneg_left ha' hε.le]

lemma radius_penalty {R T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (h₀ : k/T ≤ 1/9) (h₁ : 2*(k/T)*(1+k) ≤ ε)
    (hr : 1-k/T ≤ R) (hr' : R ≤ 1) :
    let a := R / (1-log (1+k)/T)
    8/9 ≤ a ∧ a ≤ 2 ∧ |1-a| * (1+k) ≤ ε := by
  intro a
  let d := 1-log (1+k)/T
  have hl : log (1+k) ≤ k := by linarith [log_le_sub_one_of_pos (show 0 < 1+k by positivity)]
  have hd : 1-k/T ≤ d := sub_le_sub_left (div_le_div_of_nonneg_right hl hT.le) _
  have hd' : d ≤ 1 := sub_le_self _ (div_nonneg (log_nonneg (by linarith)) hT.le)
  have hd0 : 0 < d := by linarith
  have ha : |1-a| ≤ 2*(k/T) := by
    change |1-R/d| ≤ _
    rw [show 1-R/d = (d-R)/d by rw [sub_div,div_self hd0.ne'],abs_div,abs_of_pos hd0,
      div_le_iff₀ hd0,abs_le]
    have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ d by linarith) (show 0 ≤ k/T by positivity)
    constructor <;> linarith
  exact ⟨(le_div_iff₀ hd0).mpr (by linarith),(div_le_iff₀ hd0).mpr (by linarith),
    (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1+k)).trans h₁⟩

lemma tau_growth : Tendsto (fun n : ℕ => Mk_val (n+2)) atTop atTop := by
  have hl := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  refine (hl.atTop_add (sieveConstant_spec.2.1.comp (tendsto_add_atTop_nat 2))).congr fun n => ?_
  simp only [Function.comp_apply];ring

theorem bill_penalty (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
                       let N := ((n+2:ℕ):ℝ)
                       let T := Mk_val (n+2)
                       let d := k/(N*T)
                       log (1+k)/T < 1 ∧ ∀ x ∈ simplex (n+2),
                         bill N T k x + (1/3)*((1-ratio N k (high d x).card)/(1+k))^2 ≤ 5*ε := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (sieveConstant_spec.2.1.eventually (gt_mem_nhds (lt_add_of_pos_right sieveConstant hε)))
  let L := M+1
  have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  have ha := (tendsto_const_nhds (x:=(1+k)*L)).div_atTop hN
  have hb := (tendsto_const_nhds (x:=k)).div_atTop tau_growth
  have hc := (hb.const_mul 2).mul_const (1+k)
  rw [mul_zero,zero_mul] at hc
  filter_upwards [eventually_ge_atTop L,ha.eventually (gt_mem_nhds hε),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/9)),hc.eventually (gt_mem_nhds hε),
    tau_growth.eventually (eventually_gt_atTop 0)] with n hn h₁ h₂ h₃ hT
  let N := ((n+2:ℕ):ℝ)
  let T := Mk_val (n+2)
  let d := k/(N*T)
  have hn0 : 0 < N := by unfold N;positivity
  change 0 < T at hT
  have hl : log (1+k)/T < 1 := by
    have hl : log (1+k) ≤ k := by linarith [log_le_sub_one_of_pos (show 0 < 1+k by positivity)]
    exact (div_le_div_of_nonneg_right hl hT.le).trans_lt (h₂.trans (by norm_num))
  refine ⟨hl,fun x hx => ?_⟩
  let m := (high d x).card
  let j := max m L
  have hm : m ≤ n+2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hj : j ≤ n+2 := max_le hm (by omega)
  have hmj : m ≤ j := le_max_left _ _
  have hj0 : 0 < j := by unfold j L; omega
  have hjN : (j:ℝ) ≤ N := Nat.cast_le.mpr hj
  have hlog : Mk_val m - T + log (1+k) ≤ log (ratio N k j) + ε := by
    have hhi := hM j (by unfold j L;omega)
    have hlo : log N+sieveConstant ≤ T := sieveConstant_spec.2.2 _ (by omega)
    rw [ratio,log_div (by positivity) hn0.ne',log_mul (by positivity) (by positivity)]
    linarith [Mk_val_mono hmj]
  have hgap : ratio N k j - ratio N k m ≤ ε := by
    have hl' : (j:ℝ) ≤ (m:ℝ)+L := by exact_mod_cast (show j ≤ m+L by unfold j;omega)
    rw [ratio,ratio,← sub_div]
    exact (div_le_div_of_nonneg_right (by nlinarith : (1+k)*j-(1+k)*m ≤ (1+k)*L) hn0.le).trans h₁.le
  obtain ⟨hr,hr'⟩ := rest_range hx (show 0 ≤ d by unfold d;positivity)
  rw [show ((n+2:ℕ):ℝ)*d = k/T from show N*d = k/T by unfold d;field_simp] at hr
  have h := radius_penalty hk hT h₂.le h₃.le hr hr'
  rw [bill_formula (n:=n+2) rfl hn0 hT hl]
  rw [mul_div_assoc]
  refine count_penalty hε hε1 hk ?_ hgap (by unfold ratio;positivity) ?_
    h.1 h.2.1 h.2.2 hlog
  · unfold ratio; apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmj) (by positivity)) hn0.le
  · rw [ratio,div_le_iff₀ hn0]
    exact mul_le_mul_of_nonneg_left hjN (by positivity)

end
end MaynardTaoAnalytic.Empirical
