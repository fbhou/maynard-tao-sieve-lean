module

public import MeshMotion

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The part p ≥ 5 of the quadrant. -/
variable {h b c : Tab} {s p t : ℝ}

lemma tail_low (g : Guard h b c) (s : ℝ) (hp : 5 ≤ p) :
    -(54/100)/p ≤ test h s p := by
  rw [test,line]
  exact le_mix (frac_mem _) (by rw [outer_ext g _ hp];exact (outside_range _ hp).1)
    (by rw [outer_ext g _ hp];exact (outside_range _ hp).1)

lemma tail_high (g : Guard h b c) (s : ℝ) (hp : 5 ≤ p) :
    p*test h s p ≤ 1 := by
  rw [test,line,mix_mul]
  have h₀ (i : ℕ) : p*extend h i p ≤ 1 := by
    rw [tail_product g i hp]
    split_ifs <;> first | exact min_le_right _ _ | norm_num
  exact mix_le (frac_mem _) (h₀ _) (h₀ _)

lemma tail_main (g : Guard h b c) (hp : 5 ≤ p) (hs : 1/100 ≤ s) (hu : s ≤ 299/100) :
    p*test h s p = -(54/100) := by
  have h₀ (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 299) : p*extend h i p = -(54/100) := by
    rw [tail_product g i hp,ite_eq_right (by omega),ite_eq_left (by omega)]
  rcases hu.eq_or_lt with h|h
  · rw [test,show 100*s=(↑(299:ℕ):ℝ) by rw [h];norm_num,line_cast]
    exact h₀ _ (by omega) le_rfl
  have hi : 1 ≤ idx (100*s) := Nat.le_floor (by push_cast; exact le_trans (by linarith only [hs]) (le_max_left _ _))
  have hj : idx (100*s) < 299 := by
    rw [idx,Nat.floor_lt (le_max_right _ _)]
    push_cast
    exact max_lt (by linarith only [h]) (by norm_num)
  rw [test,line,mix_mul,h₀ _ hi (by omega),h₀ _ (by omega) (by omega),mix_self]

lemma tail_late (g : Guard h b c) (hp : 5 ≤ p) (hs : 299/100 ≤ s) :
    p*test h s p ≤ 0 := by
  have hi : 299 ≤ idx (100*s) := Nat.le_floor (by push_cast;exact le_trans (by linarith only [hs]) (le_max_left _ _))
  have h₀ (i : ℕ) (hi : 299 ≤ i) : p*extend h i p ≤ 0 := by
    rw [tail_product g i hp,ite_eq_right (by omega)]
    split <;> norm_num
  rw [test,line,mix_mul]
  exact mix_le (frac_mem _) (h₀ _ hi) (h₀ _ (by omega))

lemma cube_support (ht : 0 ≤ t) (hp : 5 ≤ p) :
    9/2 ≤ p+t^3-(54/100)*t := by
  rcases le_total t (4/5) with h|h
  · linarith only [hp,pow_nonneg ht 3,h]
  have h₁ : (54/100:ℝ) ≤ t^2 := by nlinarith only [h]
  linarith only [hp,mul_le_mul_of_nonneg_right h₁ ht]

lemma outer_integrand (g : Guard h b c) (hp : 5 ≤ p) (s : ℝ) (ht : 0 ≤ t) :
    -(12/100) ≤ term (test h) s p t := by
  have hv := pow_nonneg ht 3
  let z := test h (s-t^2) (p+t^3)
  have hl : -(54/100)/(p+t^3) ≤ z := tail_low g _ (by linarith only [hp,hv])
  have hh : 0 < p+t^3 := by linarith only [hp,hv]
  have hk := (div_le_iff₀ hh).mp hl
  have hr := cube_support ht hp
  have h₁ : 0 < (1+t*z)*(p+t^3) := by
    linarith only [hr,mul_le_mul_of_nonneg_left hk ht]
  have hd := pos_of_mul_pos_left h₁ hh.le
  apply (le_div_iff₀ hd).mpr
  apply (mul_le_mul_iff_left₀ hh).mp
  linarith only [hk,hr,mul_le_mul_of_nonneg_left hk ht]

lemma outer_integral (g : Guard h b c) (hp : 5 ≤ p) (hs : 0 ≤ s) :
    -(12/100)*√s ≤ ∫ t in Icc 0 (√s),term (test h) s p t := by
  have he := setIntegral_mono_on
    (integrableOn_const (C:=-(12/100:ℝ)) (μ:=volume) isCompact_Icc.measure_lt_top.ne)
    ((regular g).term_cont hs (show 0 ≤ p by linarith only [hp])).integrableOn_Icc
    measurableSet_Icc (fun _ ht => outer_integrand g hp _ ht.1)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal (sqrt_nonneg s),mul_comm] at he
  exact he

end
end XorOpenProblems.PriceTable
