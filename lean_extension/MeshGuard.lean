module

public import MeshData

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounds for the price itself and for the product with the marked
statistic. -/
variable {h b c : Tab} {s p : ℝ} {i : ℕ}

lemma extend_abs (g : Guard h b c) (i : ℕ) (p : ℝ) :
    |extend h i p| ≤ 10 := by
  have h₀ := extend_range g i p
  exact abs_le.mpr ⟨by linarith only [h₀.1],h₀.2⟩

lemma product_low (g : Guard h b c) (i : ℕ) (hp : 0 ≤ p) (h₀ : p ≤ 5)
    {j : ℕ} (hj : 80*p ≤ j+1) : -(56/100) ≤ p*h i j := by
  rcases le_total 0 (h i j) with hd|hd
  · linarith only [mul_nonneg hp hd]
  have he : p ≤ min (400:ℝ) (j+1)/80 := by
    rw [le_div_iff₀ (by norm_num)]
    exact le_min (by linarith only [h₀]) (by linarith only [hj])
  exact (g.floor i j).trans (mul_le_mul_of_nonpos_right he hd)

lemma extend_product (g : Guard h b c) (i : ℕ) (hp : 0 ≤ p) :
    p*extend h i p ∈ Icc (-(56/100)) 80 := by
  rcases le_total p 5 with h₀|h₀
  · have hu := extend_range g i p
    refine ⟨?_,(mul_le_mul_of_nonneg_left hu.2 hp).trans (by linarith only [h₀])⟩
    have h₁ := (idx_mem (show 0 ≤ 80*p by positivity)).2
    rw [inner_ext _ _ h₀,line,mix_mul]
    exact le_mix (frac_mem _) (product_low g i hp h₀ h₁)
      (product_low g i hp h₀ (by push_cast;linarith only [h₁]))
  rw [outer_ext g i h₀]
  have hp' : 0 < p := by linarith only [h₀]
  have hv := outside_range i h₀
  have he := (div_le_iff₀ hp').mp hv.1
  have hf := (le_div_iff₀ hp').mp hv.2
  exact ⟨by linarith only [he],by linarith only [hf]⟩

lemma test_product (g : Guard h b c) (s : ℝ) (hp : 0 ≤ p) :
    p*test h s p ∈ Icc (-(56/100)) 80 := by
  rw [test,line,mix_mul]
  exact mix_range (frac_mem _) (extend_product g _ hp) (extend_product g _ hp)

lemma test_guard (g : Guard h b c) (s : ℝ) (hp : 0 ≤ p) {x : ℝ}
    (hs : mark x ≤ p) :
    1/8 ≤ 1+√x*test h s p := by
  have hv := test_range g s p
  rcases le_total x 1 with h₁|h₁
  · have he : √x ≤ 1 := by simpa using sqrt_le_sqrt h₁
    linarith only [mul_le_mul_of_nonneg_left hv.1 (sqrt_nonneg x),he]
  have he : √x ≤ p := (le_mul_of_one_le_left (sqrt_nonneg x) h₁).trans hs
  rcases le_total 0 (test h s p) with hz|hz
  · linarith only [mul_nonneg (sqrt_nonneg x) hz]
  linarith only [(test_product g s hp).1,mul_le_mul_of_nonpos_right he hz]

lemma test_inside (h : Tab) (s : ℝ) (hp : p ≤ 5) : test h s p = inside h s p := by
  simp only [test,inside,inner_ext _ _ hp]

lemma outer_compare (g : Guard h b c) (i : ℕ) (hp : 5 ≤ p) (hp' : p ≤ 13) :
    line (h i) (80*p) ≤ extend h i p := by
  rw [outer_ext g i hp,line_cap (g.last i)
    (by push_cast;linarith only [hp] : (↑(400:ℕ):ℝ) ≤ 80*p)]
  have h₀ : 0 < p := by linarith only [hp]
  unfold tip outside
  split_ifs
  · exact le_min le_rfl ((le_div_iff₀ h₀).mpr (by linarith only [hp']))
  · exact (le_div_iff₀ h₀).mpr (by linarith only [hp])
  exact le_rfl

lemma compare_test (g : Guard h b c) (s : ℝ) (hp : p ≤ 13) :
    inside h s p ≤ test h s p := by
  rcases le_total p 5 with hv|hv
  · exact (test_inside h s hv).symm.le
  exact line_mono (fun i => outer_compare g i hv hp) _

lemma test_end (g : Guard h b c) (hs : 4 ≤ s) (p : ℝ) : test h s p = 0 := by
  refine line_cap (i:=400) ?_ (by push_cast;linarith only [hs])
  intro i hi
  rcases le_total p 5 with hv|hv
  · rw [inner_ext _ _ hv]
    exact line_const (g.first i hi)
  rw [outer_ext g i hv,outside,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma test_tail_nn (g : Guard h b c) (hs : 3 ≤ s) (p : ℝ) : 0 ≤ test h s p :=
  line_lower_tail (i:=300) (fun i hi => extend_nonneg g (Or.inr hi) p)
    (by push_cast;linarith only [hs])

end
end XorOpenProblems.PriceTable
