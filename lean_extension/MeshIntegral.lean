module

public import MeshTranslate

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate the translated prices with a common upper endpoint.
The change of upper endpoint in the slack variable is handled separately. -/
variable {h b c : Tab} {w x y s p t : ℝ} {i j : ℕ}

def total (h : Tab) (s p : ℝ) := ∫ t in Icc 0 (√s),costAt h s p t
def fixed (h : Tab) (s p : ℝ) := ∫ t in Icc (0:ℝ) 2,costAt h s p t

lemma profile_cont (hh : box h) (s p : ℝ) : Continuous (profile h s p) :=
  (grid_cont h hh).comp ((continuous_const.sub (continuous_id'.pow 2)).prodMk
    (continuous_const.add (continuous_id'.pow 3)))

lemma cost_cont (hh : box h) (s p : ℝ) :
    ContinuousOn (costAt h s p) (Icc (0:ℝ) 2) :=
  (profile_cont hh s p).continuousOn.div
    (continuousOn_const.add (continuousOn_id.mul (profile_cont hh s p).continuousOn))
    (fun _ ht => (denom_pos ht (GridRange hh _ _)).ne')

lemma total_int (hh : box h) (hs : s ≤ 4) (p : ℝ) :
    IntegrableOn (costAt h s p) (Icc 0 (√s)) := by
  have h₀ : √s ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  exact ((cost_cont hh _ _).mono (Icc_subset_Icc le_rfl h₀)).integrableOn_Icc

lemma inner_integral (g : Guard h b c) (hs : s ∈ Icc 0 4) (hp : p ∈ Icc 0 5) :
    2*total h s p ≤ integralPrice h s p := by
  rw [integralPrice,total]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine setIntegral_mono_on (total_int g.range hs.2 _)
    ((regular g).term_cont hs.1 hp.1).integrableOn_Icc measurableSet_Icc ?_
  intro t ht
  have ht' : t ≤ 2 := ht.2.trans (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hs.2]⟩)
  have hq : p+t^3 ≤ 13 := by
    linarith only [hp.2,pow_le_pow_left₀ ht.1 ht' 3]
  exact F_mono ⟨ht.1,ht'⟩ (GridRange g.range _ _) (test_range g _ _) (compare_test g _ hq)

lemma integral_p (g : Guard h b c) (hs : s ≤ 4) (j : ℕ) (hw : w ∈ Icc 0 1) :
    mix w (total b s (nodeP j)) (total b s (nodeP (j+1))) ≤
      total h s (((j:ℝ)+w)/80) := by
  have hi := total_int g.mid hs (nodeP j)
  have hj := total_int g.mid hs (nodeP (j+1))
  rw [total,total,total,mix_integral hi hj]
  refine setIntegral_mono_on (mix_on hi hj _) (total_int g.range hs _)
    measurableSet_Icc (fun t ht => price_p g _ j hw ⟨ht.1,ht.2.trans ?_⟩)
  exact sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

lemma fixed_s (g : Guard h b c) (p : ℝ) (hi : i < 400) (hw : w ∈ Icc 0 1) :
    mix w (fixed c (nodeS i) p) (fixed c (nodeS (i+1)) p) ≤
      fixed b (((i:ℝ)+w)/100) p := by
  have h₁ := (cost_cont (h:=c) g.low (nodeS i) p).integrableOn_Icc (μ:=volume)
  have h₂ := (cost_cont (h:=c) g.low (nodeS (i+1)) p).integrableOn_Icc (μ:=volume)
  rw [fixed,fixed,fixed,mix_integral h₁ h₂]
  exact setIntegral_mono_on (mix_on h₁ h₂ _) (cost_cont g.mid _ _).integrableOn_Icc
    measurableSet_Icc (fun _ ht => price_s g p hi hw ht)

end
end XorOpenProblems.PriceTable
