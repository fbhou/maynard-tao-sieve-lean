module

public import MeshSuffix

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Pass from grid nodes to the complete two-dimensional rectangle. -/
variable {h b c : Tab} {s p t w u : ℝ} {i j : ℕ}

def endCost (b : Tab) (s p : ℝ) := ∫ t in Icc (√s) 2,initial b p t

lemma fixed_eq (hh : box h) (hs : s ≤ 4) (p : ℝ) :
    fixed h s p = total h s p+endCost h s p := by
  have hu : √s ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [fixed,total,split_Icc (sqrt_nonneg s) hu (cost_cont hh s p)]
  apply congrArg (_ + ·)
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => cost_zero _ _ ht.1

lemma end_mix (g : Guard h b c) (p : ℝ) (hi : i < 400) (hw : w ∈ Icc 0 1) :
    endCost b ((i+w)/100) p ≤ mix w (endCost c (nodeS i) p) (endCost c (nodeS (i+1)) p) := by
  have he (x : ℝ) : endCost c x p = endCost b x p := by
    simp only [endCost,initial,g.init]
  rw [he,he]
  have hv : mix w (nodeS i) (nodeS (i+1)) = (i+w)/100 := by
    unfold mix nodeS;push_cast;ring
  have hl : nodeS i ≤ (i+w)/100 := by unfold nodeS;linarith only [hw.1]
  have hu : ((i:ℝ)+w)/100 ≤ nodeS (i+1) := by unfold nodeS;push_cast;linarith only [hw.2]

  have ha := sqrt_mix (baseS i) (baseS (i+1)) hw
  rw [hv] at ha
  exact suffix _ (initial_cont g p) (initial_anti g p)
    (fun _ ht => initial_nn g _ ht) (sqrt_nonneg _) (sqrt_le_sqrt hl) (sqrt_le_sqrt hu)
    (sortS hi) hw ha

lemma integral_s (g : Guard h b c) (p : ℝ) (hi : i < 400) (hw : w ∈ Icc 0 1) :
    mix w (total c (nodeS i) p) (total c (nodeS (i+1)) p) ≤
      total b (((i:ℝ)+w)/100) p := by
  have h₁ := fixed_s g p hi hw
  have hs : ((i:ℝ)+w)/100 ≤ 4 := by
    have h₂ : (↑(i+1:ℕ):ℝ) ≤ 400 := by exact_mod_cast hi
    push_cast at h₂
    linarith only [hw.2,h₂]
  rw [fixed_eq g.low (endS hi.le),fixed_eq g.low (endS hi),
    fixed_eq g.mid hs,←mix_add] at h₁
  linarith only [h₁,end_mix g p hi hw]

def rectangle (f : Tab) (i j : ℕ) (w u : ℝ) :=
  mix w (mix u (f i j) (f i (j+1))) (mix u (f (i+1) j) (f (i+1) (j+1)))

lemma rectangle_mono {f g : Tab} (hi : i < 400) (hj : j < 400)
    (hw : w ∈ Icc 0 1) (hu : u ∈ Icc 0 1)
    (hf : ∀ i ≤ 400,∀ j ≤ 400,f i j ≤ g i j) :
    rectangle f i j w u ≤ rectangle g i j w u :=
  mix_mono hw (mix_mono hu (hf _ hi.le _ hj.le) (hf _ hi.le _ hj))
    (mix_mono hu (hf _ hi _ hj.le) (hf _ hi _ hj))

lemma integral_rect (g : Guard h b c) (hi : i < 400)
    (hw : w ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (hs : s ∈ Icc 0 4) (hp : p ∈ Icc 0 5)
    (he : s = ((i:ℝ)+w)/100) (hf : p = ((j:ℝ)+u)/80) :
    rectangle (fun i j => 2*total c (nodeS i) (nodeP j)) i j w u ≤
      integralPrice h s p := by
  refine le_trans ?_ (inner_integral g hs hp)
  simp only [rectangle,←mix_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mix_swap,hf]
  refine le_trans ?_ (integral_p g hs.2 j hu)
  rw [he]
  exact mix_mono hu (integral_s g _ hi hw) (integral_s g _ hi hw)

lemma rectangle_value (h : Tab) (i j : ℕ) (hw : w ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    inside h (((i:ℝ)+w)/100) (((j:ℝ)+u)/80) = rectangle h i j w u := by
  rw [inside,mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (80:ℝ) ≠ 0),line_plus _ i hw,line_plus _ j hu,
    line_plus _ j hu,rectangle]

end
end XorOpenProblems.PriceTable
