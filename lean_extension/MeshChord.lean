module

public import MeshTents
public import MeshGeometry

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A common affine minorant of the shifted reciprocal price on
a subinterval. This costs only a mass and a first moment. -/
variable {z a b m j x : ℝ}

def Centered (a b m j : ℝ) :=
  0 ≤ a ∧ a ≤ m ∧ m ≤ j ∧ j ≤ b ∧ b ≤ 2 ∧
    (b-m)*(m-a) ≤ (j-m)*(3-b-a+m)

lemma chord_mean (h : Centered a b m j)
    (hz : z ∈ Icc (-(3/10)) 10) :
    0 ≤ (j-m)+z*(j*(a+b-m)-a*b) := by
  obtain ⟨ha,ham,hmj,hjb,hb,hd⟩ := h
  have h₁ : 0 ≤ j*(a+b-m)-a*b := by
    linarith only [mul_nonneg (sub_nonneg.mpr hmj)
      (show 0 ≤ a+b-m by linarith),mul_nonneg
      (sub_nonneg.mpr (hmj.trans hjb)) (sub_nonneg.mpr ham)]
  have h₂ : j*(a+b-m)-a*b ≤ 3*(j-m) := by linarith only [hd]
  linarith only [h₂,hmj,mul_le_mul_of_nonneg_right hz.1 h₁]

lemma positive_affine (hz : z ∈ Icc (-(3/10)) 10) (hp : 0 ≤ z)
    (hx : x ∈ Icc (0:ℝ) 2) (hm : m ∈ Icc (0:ℝ) 2) :
    (z^2/(1+m*z)^2)*(m-x) ≤ F x z - F m z := by
  have hd := denom_pos hx hz
  have ht := denom_pos hm hz
  have he : F x z-F m z=(z^2*(m-x))/((1+x*z)*(1+m*z)) := by
    rw [F,F,div_sub_div _ _ hd.ne' ht.ne']
    ring
  rw [he,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg hp 3) (sq_nonneg (m-x))) ht.le]

lemma negative_affine (h : Centered a b m j)
    (hz : z ∈ Icc (-(3/10)) 10) (hn : z ≤ 0) (hx : x ∈ Icc a b) :
    (z^2/((1+a*z)*(1+b*z)))*(m-x) ≤ F x z-F j z := by
  have hh := chord_mean h hz
  obtain ⟨ha,ham,hmj,hjb,hb,hd⟩ := h
  have hd₁ := denom_pos ⟨ha,by linarith only [ham,hmj,hjb,hb]⟩ hz
  have hd₂ := denom_pos ⟨ha.trans hx.1 |>.trans hx.2,hb⟩ hz
  have hd₃ := denom_pos ⟨ha.trans hx.1,hx.2.trans hb⟩ hz
  have hd₄ := denom_pos ⟨(ha.trans ham).trans hmj,hjb.trans hb⟩ hz
  have he : F x z-F j z=(z^2*(j-x))/((1+x*z)*(1+j*z)) := by
    rw [F,F,div_sub_div _ _ hd₃.ne' hd₄.ne'];ring
  rw [he,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg z) hd₃.le) hh
  have h₂ := mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg z) hd₄.le) (neg_nonneg.mpr hn))
    (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  linarith only [h₁,h₂]

def argument (m j z : ℝ) := if z < 0 then j else m

lemma affine (h : Centered a b m j) (hz : z ∈ Icc (-(3/10)) 10) :
    ∃ α : ℝ,0 ≤ α ∧ ∀ x ∈ Icc a b,
      1+F (argument m j z) z + α*(m-x) ≤ 1+F x z := by
  have h₀ := h
  obtain ⟨ha,ham,hmj,hjb,hb,_⟩ := h₀
  by_cases hn : z < 0
  · have hd₁ := denom_pos ⟨ha,by linarith⟩ hz
    have hd₂ := denom_pos ⟨(ha.trans ham).trans (hmj.trans hjb),hb⟩ hz
    refine ⟨z^2/((1+a*z)*(1+b*z)),by positivity,fun x hx => ?_⟩
    rw [argument,ite_eq_left hn]
    linarith only [negative_affine h hz hn.le hx]
  refine ⟨z^2/(1+m*z)^2,by positivity,fun x hx => ?_⟩
  rw [argument,ite_eq_right hn]
  linarith only [positive_affine hz (le_of_not_gt hn) ⟨ha.trans hx.1,hx.2.trans hb⟩
    ⟨ha.trans ham,hmj.trans (hjb.trans hb)⟩]

end
end XorOpenProblems.PriceTable
