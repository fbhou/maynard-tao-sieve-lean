module

public import MeshReproduce

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Tensor product weights on the translated node grid. -/
variable {h b c : Tab} {t x : ℝ} {i j k l : ℕ}

def tent (k l : ℕ) (t : ℝ) := 2*hat k (100*t^2)*flatHat l (80*t^3)
def piece (k l : ℕ) (z t : ℝ) := tent k l t*(1+F t z)
def entry (c : Tab) (i j k l : ℕ) (t : ℝ) := piece k l (c (i-k) (j+l)) t

lemma tents (g : Guard h b c) (hi : i ≤ 400) (j : ℕ) (ht : t ∈ Icc 0 (√(nodeS i))) :
    (∑ k ∈ Finset.range (i+1),∑ l ∈ Finset.range 401,entry c i j k l t) ≤
      2*(1+costAt c (nodeS i) (nodeP j) t) := by
  have ht₂ : t ∈ Icc (0:ℝ) 2 := ⟨ht.1,ht.2.trans (sortS hi)⟩
  have h₁ : 100*t^2 ≤ i := by
    have h := (Real.le_sqrt ht.1 (baseS i)).mp ht.2
    rw [nodeS] at h
    linarith only [h]
  have h₂ : 0 ≤ 80*t^3 := mul_nonneg (by norm_num) (pow_nonneg ht.1 _)
  have h₃ := Jensen g.low ht₂ ((i:ℝ)-100*t^2) ((j:ℝ)+80*t^3)
  rw [←hats_before _ (by positivity) h₁] at h₃

  have hv (r l : ℕ) (hl : 400 ≤ l) : toGrid c t r l = toGrid c t r 400 := by
    rw [toGrid,toGrid,g.cap r l hl]
  have hh (r : ℕ) := (hats_after (toGrid c t r) (hv r) j h₂).symm
  simp_rw [hh] at h₃
  rw [costAt,profile,inside,nodeS,nodeP,
    show 100*((i:ℝ)/100-t^2) = i-100*t^2 by ring,
    show 80*((j:ℝ)/80+t^3) = j+80*t^3 by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold entry piece tent toGrid
  ring

lemma piece_cont {z : ℝ} (hz : z ∈ Icc (-(3/10)) 10) (k l : ℕ) :
    ContinuousOn (piece k l z) (Icc (0:ℝ) 2) := by
  have h : ContinuousOn (fun t => F t z) (Icc (0:ℝ) 2) :=
    continuousOn_const.div (by fun_prop) (fun _ ht => (denom_pos ht hz).ne')
  exact (show Continuous (tent k l) by unfold tent;fun_prop).continuousOn.mul
    (continuousOn_const.add h)

lemma piece_nn {z : ℝ} (hz : z ∈ Icc (-(3/10)) 10) (k l : ℕ)
    (ht : t ∈ Icc (0:ℝ) 2) : 0 ≤ piece k l z t :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hat_nn _ _)) (flatHat_nn _ _)) (F_nn ht hz)

def elem (c : Tab) (i j k l : ℕ) := ∫ t in Icc 0 (√(nodeS i)),entry c i j k l t
def strip (c : Tab) (i j k : ℕ) := ∑ l ∈ Finset.range 401,elem c i j k l

lemma elem_nn (hc : box c) (hi : i ≤ 400) (j k l : ℕ) : 0 ≤ elem c i j k l :=
  setIntegral_nonneg measurableSet_Icc (fun _ ht => piece_nn (hc _ _) _ _
    ⟨ht.1,ht.2.trans (sortS hi)⟩)

lemma total_bound (g : Guard h b c) (hi : i ≤ 400) (j : ℕ) :
    (∑ k ∈ Finset.range (i+1),strip c i j k) ≤
      2*√(nodeS i)+2*total c (nodeS i) (nodeP j) := by
  let I := Icc 0 (√(nodeS i))
  have hi' : I ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc le_rfl (sortS hi)
  have he (k l : ℕ) : IntegrableOn (entry c i j k l) I :=
    ((piece_cont (g.low _ _) _ _).mono hi').integrableOn_Icc
  have hf (k : ℕ) : IntegrableOn (fun t => ∑ l ∈ Finset.range 401,entry c i j k l t) I :=
    integrable_finsetSum _ (fun l _ => he k l)
  have h₁ := integrableOn_const (C:=(1:ℝ)) (μ:=volume) (s:=I) isCompact_Icc.measure_lt_top.ne
  have h₂ := total_int (h:=c) g.low (endS hi) (nodeP j)
  have ht : IntegrableOn (fun t => 1+costAt c (nodeS i) (nodeP j) t) I := h₁.integrable.add h₂
  have hr := setIntegral_mono_on
    (integrable_finsetSum (Finset.range (i+1)) (fun k _ => hf k))
    (ht.integrable.const_mul 2) measurableSet_Icc (fun _ hx => tents g hi j hx)
  rw [integral_finsetSum _ (fun k _ => hf k),integral_const_mul,integral_add h₁ h₂,
    setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal (sqrt_nonneg (nodeS i)),mul_one,mul_add] at hr
  refine le_trans (le_of_eq ?_) hr
  exact Finset.sum_congr rfl fun k _ =>
    (integral_finsetSum (Finset.range 401) (fun l _ => he k l)).symm

end
end XorOpenProblems.PriceTable
