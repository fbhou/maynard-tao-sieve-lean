module

public import MaynardTaoAnalytic.ThinLift

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Quantitative contraction bound for the tapered window. -/
open Set
def factor (α : ℝ) := (1+α)^2 * exp α

lemma factor_positive {α : ℝ} (ha : 0 ≤ α) : 0 < factor α := by unfold factor; positivity

namespace Ground
variable {n : ℕ} (u : Ground n) {b k t y δ α : ℝ}

lemma taper_move (ht : t ∈ Icc (1:ℝ) (1+α)) (hb : 0 ≤ b)
    (hy : 0 ≤ y) : (taper b).val (t⁻¹*y) ≤ (1+α)^2 * (taper b).val y := by
  have h := ht.1
  have ht0 : 0 < t := by linarith
  rw [taper_eq hb (by positivity),taper_eq hb hy]
  have h₁ : 1+b*y ≤ (1+α)*(1+b*(t⁻¹*y)) := by
    refine le_trans (b:=t*(1+b*(t⁻¹*y))) ?_ (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    field_simp;linarith
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+b*y) h₁ 2
  rw [mul_pow] at h₂
  field_simp at h₂ ⊢
  linarith

lemma taper_power (ha : 0 ≤ α) (ht : t ∈ Icc (1:ℝ) (1+α)) (hy : y ∈ Icc (0:ℝ) δ)
    (hd : ((n+1:ℕ):ℝ)*δ ≤ α) :
    √((t+y)^(n+1)) ≤ exp α * √(t^(n+1)) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hd0 := hy.1.trans hy.2
  have hm : t+y ≤ t*exp δ := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp δ) ht0.le,
      mul_le_mul_of_nonneg_right ht.1 hd0,hy.2]
  have hpow := pow_le_pow_left₀ (show 0 ≤ t+y by linarith [hy.1]) hm (n+1)
  rw [mul_pow,← exp_nat_mul] at hpow
  have h := exp_le_exp.mpr hd
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h' := h.trans (le_self_pow₀ (one_le_exp_iff.mpr ha) (by norm_num : (2:ℕ) ≠ 0))
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ t^(n+1) by positivity)]

lemma thin_point (ha : 0 ≤ α) (ht : t ∈ Icc (1:ℝ) (1+α)) (hb : 0 ≤ b)
    (hy : y ∈ Icc (0:ℝ) δ) (hd : ((n+1:ℕ):ℝ)*δ ≤ α) (hu : 1+α+δ ≤ 3) (x : Vec n) :
    u.trimmed b k ((0:Fin (n+1)).insertNth (t⁻¹*y) x) / (factor α*√(t^(n+1))) ≤
      (taper b).val y * u.thin (1+α+δ) (put 0 (point t x) y) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have htop : t+y ≤ 1+α+δ := add_le_add ht.2 hy.2
  have ht' : t+y ∈ Icc (1:ℝ) 3 := ⟨by linarith [ht.1,hy.1],htop.trans hu⟩
  have hty : 0 < t+y := by linarith [ht'.1]
  let z : Vec (n+1) := (0 : Fin (n+1)).insertNth (t⁻¹*y) x
  have hz : (put 0 (point t x) y).2 = t • z := by
    ext j
    refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
    · simp only [z,put_self,Pi.smul_apply,smul_eq_mul,Fin.insertNth_apply_same,
        mul_inv_cancel_left₀ ht0.ne']
    · intro l; simp only [put,point,z,Pi.smul_apply,Fin.insertNth_apply_succAbove]
  have hr : rad (put 0 (point t x) y) = t+y := by rw [rad_put,rad_point,add_comm]
  rw [trimmed,Fin.insertNth_apply_same]
  by_cases hc : t⁻¹*y ∈ Icc (0:ℝ) (k/b)
  · have hle := u.dec z ((t+y)⁻¹*t) ⟨by positivity,by
      rw [inv_mul_eq_div,div_le_one hty];linarith [hy.1]⟩
    rw [indicator_of_mem hc,thin,hr,ite_eq_left htop,lift,hr,ite_eq_left ht',hz,smul_smul]
    have hp := (taper b).pos y
    have hF := u.pos (((t+y)⁻¹*t) • z)
    refine le_trans (b := ((1+α)^2 * (taper b).val y * u.raw (((t+y)⁻¹*t) • z)) /
      (factor α * √(t^(n+1)))) ?_ ?_
    · exact div_le_div_of_nonneg_right (mul_le_mul (taper_move ht hb hy.1) hle
        (u.pos _) (by positivity)) (mul_nonneg (factor_positive ha).le (sqrt_nonneg _))
    · rw [factor,mul_assoc ((1+α)^2),mul_assoc ((1+α)^2),mul_div_mul_left _ _ (by positivity),
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (taper_power ha ht hy hd)
  · rw [indicator_of_notMem hc,zero_div]
    exact mul_nonneg ((taper b).pos _) (u.thin_pos _ _)

lemma trim_scale (ht0 : 0 < t) (ht : t ≤ 2) (hk : 0 ≤ k/b) (x : Vec n) :
    (∫ y in Icc (0:ℝ) (2*(k/b)), u.trimmed b k ((0 : Fin (n+1)).insertNth (t⁻¹*y) x)) =
      t * T_op 0 (u.trimmed b k) x := by
  let i : Fin (n+1) := 0
  have hs := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
    (fun a : ℝ => u.trimmed b k (i.insertNth a x)) ht0.le
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at hs
  rw [T_op,u.trim_extend,← hs,← integral_indicator measurableSet_Icc]
  congr 1;ext y
  by_cases hy : y ∈ Icc (0:ℝ) (2*(k/b))
  · rw [indicator_of_mem hy]
  rw [indicator_of_notMem hy]
  symm
  have he : t⁻¹*y ∉ Icc (0:ℝ) (k/b) := by
    intro h
    refine hy ⟨nonneg_of_mul_nonneg_right h.1 (inv_pos.mpr ht0),?_⟩
    have h₁ := h.2
    rw [inv_mul_eq_div,div_le_iff₀ ht0] at h₁
    linarith [mul_le_mul_of_nonneg_left ht hk]
  rw [trimmed,show (i.insertNth (α:=fun _ => ℝ) (t⁻¹*y) x) 0 = t⁻¹*y by
    simp only [i,Fin.insertNth_apply_same],indicator_of_notMem he]

lemma thin_contract (ha : 0 ≤ α) (ha1 : α ≤ 1) (ht : t ∈ Icc (1:ℝ) (1+α))
    (hb : 0 < b) (hk : 0 ≤ k) (he : δ = 2*(k/b)) (hd : ((n+1:ℕ):ℝ)*δ ≤ α)
    (hu : 1+α+δ ≤ 3) (x : Vec n) :
    t * T_op 0 (u.trimmed b k) x / (factor α*√(t^(n+1))) ≤
      D (taper b) 0 δ (u.thin (1+α+δ)) (point t x) := by
  have ht0 : 0 < t := by linarith [ht.1]
  rw [← u.trim_scale ht0 (by linarith [ht.2]) (div_nonneg hk hb.le),← he,← integral_div,D]
  have hm : Measurable (fun y => u.trimmed b k ((0:Fin (n+1)).insertNth (t⁻¹*y) x)) := by
    apply (u.trim_meas _ _).comp
    refine Measurable.of_eval fun j => ?_
    refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
    · simp only [Fin.insertNth_apply_same];fun_prop
    · intro k;simp only [Fin.insertNth_apply_succAbove];fun_prop
  obtain ⟨B,_,hB⟩ := u.bdd
  have hi : IntegrableOn (fun y => u.trimmed b k ((0:Fin (n+1)).insertNth (t⁻¹*y) x))
      (Icc (0:ℝ) δ) volume := by
    refine (integrableOn_const (C:=B) isCompact_Icc.measure_lt_top.ne).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (u.trim_range _ _ _).1]
    exact (u.trim_range _ _ _).2.trans (hB _)
  have hg := u.thin_good (1+α+δ)
  obtain ⟨C,_,hc⟩ := hg.bdd
  have hj : IntegrableOn (fun y => (taper b).val y*u.thin (1+α+δ) (put 0 (point t x) y))
      (Icc (0:ℝ) δ) volume := by
    have hx := (hg.meas.comp (put_meas 0)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun y : ℝ => (point t x,y)))
    refine (integrableOn_const (C:=C) isCompact_Icc.measure_lt_top.ne).mono'
      (((taper b).meas.mul hx).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((taper _).pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((taper _).le _)).trans (hc _)
  exact setIntegral_mono_on (hi.div_const _) hj measurableSet_Icc fun y hy =>
    u.thin_point ha ht hb.le hy hd hu x

end Ground
end
end MaynardTaoAnalytic.Fock
