module

public import MeshIntegral

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Endpoint compensation. Only the price along the initial row is
used outside the physical integration interval. -/
variable {A B C w x y s p t : ℝ} {i : ℕ}

lemma sqrt_mix (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : w ∈ Icc 0 1) :
    mix w (√x) (√y) ≤ √(mix w x y) := by
  apply Real.le_sqrt_of_sq_le
  unfold mix
  linarith only [mul_nonneg (mul_nonneg hw.1 (weights hw).2) (sq_nonneg (√x-√y)),
    congrArg ((1-w) * ·) (sq_sqrt hx),congrArg (w * ·) (sq_sqrt hy)]

lemma suffix (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 2)) (hd : AntitoneOn f (Icc 0 2))
    (hn : ∀ t ∈ Icc (0:ℝ) 2,0 ≤ f t)
    (ha : 0 ≤ A) (hab : A ≤ B) (hbc : B ≤ C) (hc : C ≤ 2)
    (hw : w ∈ Icc 0 1) (hm : mix w A C ≤ B) :
    (∫ t in Icc B 2,f t) ≤ mix w (∫ t in Icc A 2,f t) (∫ t in Icc C 2,f t) := by
  have hb := ha.trans hab
  have hu := hbc.trans hc
  have hj : B ∈ Icc (0:ℝ) 2 := ⟨hb,hu⟩
  have h₁ := setIntegral_mono_on
    (integrableOn_const (μ:=volume) (C:=f B) isCompact_Icc.measure_lt_top.ne)
    (hf.mono (Icc_subset_Icc ha hu)).integrableOn_Icc measurableSet_Icc
    (fun t ht => hd (Icc_subset_Icc ha hu ht) hj ht.2)

  have h₂ := setIntegral_mono_on (hf.mono (Icc_subset_Icc hb hc)).integrableOn_Icc
    (integrableOn_const (μ:=volume) (C:=f B) isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (fun t ht => hd hj (Icc_subset_Icc hb hc ht) ht.1)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h₁
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hbc)] at h₂
  have h₃ := split_Icc hab hu (hf.mono (Icc_subset_Icc ha le_rfl))
  have h₄ := split_Icc hbc hc (hf.mono (Icc_subset_Icc hb le_rfl))
  rw [h₃,h₄,mix]
  unfold mix at hm
  linarith only [mul_le_mul_of_nonneg_left h₁ (weights hw).2,
    mul_le_mul_of_nonneg_left h₂ hw.1,mul_le_mul_of_nonneg_right hm (hn _ hj)]

lemma cost_zero {h : Tab} (s p : ℝ) (ht : √s ≤ t) :
    costAt h s p t = F t (line (h 0) (80*(p+t^3))) := by
  have hh : s ≤ t^2 := (sqrt_le_iff.mp ht).2
  rw [costAt,profile,inside,line_off _ (by linarith only [hh] : 100*(s-t^2) ≤ 0)]

variable {h b c : Tab}

def initial (b : Tab) (p t : ℝ) := F t (line (b 0) (80*(p+t^3)))

lemma initial_nn (g : Guard h b c) (p : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
    0 ≤ initial b p t := by
  have h₀ : 0 ≤ line (b 0) (80*(p+t^3)) := le_mix (frac_mem _) (g.head _) (g.head _)
  exact div_nonneg h₀ (add_nonneg zero_le_one (mul_nonneg ht.1 h₀))

lemma initial_anti (g : Guard h b c) (p : ℝ) :
    AntitoneOn (initial b p) (Icc 0 2) := by
  intro x hx y hy hxy
  let u := line (b 0) (80*(p+x^3))
  let v := line (b 0) (80*(p+y^3))
  have hu : 0 ≤ u := le_mix (frac_mem _) (g.head _) (g.head _)
  have hv : 0 ≤ v := le_mix (frac_mem _) (g.head _) (g.head _)
  have h : v ≤ u := line_anti g.decrease
    (by linarith only [pow_le_pow_left₀ hx.1 hxy 3])
  change v/(1+y*v) ≤ u/(1+x*u)
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy.1 hv))
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.1 hu))]
  linarith only [h,mul_le_mul_of_nonneg_right hxy (mul_nonneg hu hv)]

lemma initial_cont (g : Guard h b c) (p : ℝ) : ContinuousOn (initial b p) (Icc 0 2) := by
  refine (cost_cont (h:=b) g.mid 0 p).congr ?_
  intro t ht
  rw [cost_zero _ _ (by simpa using ht.1 : √(0:ℝ) ≤ t)]
  rfl

end
end XorOpenProblems.PriceTable
