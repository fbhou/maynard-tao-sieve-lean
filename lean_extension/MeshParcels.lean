module

public import MeshPrimitive

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Lower bounds over a list of disjoint intervals. No coverage
assumption is required because of the shift by one. -/
variable {i k l a b cap last : ℕ} {s : Tile} {z u v : ℝ}

lemma tile_lower (hs : inSpan k l cap a b s=true) (hl : l ≤ 400)
    (hz : z ∈ Icc (-(3/10)) 10) (hb : fine b ≤ 2)
    (hu : ∀ x ∈ Icc (fine a) (fine b),u-v*x ≤ 1+F x z) :
    u*((s.mom k l primitive0:ℝ)/common)-v*((s.mom k l primitive1:ℝ)/common) ≤
      ∫ t in Icc (point s.lo) (point s.hi),piece k l z t := by
  simp only [inSpan,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hx,h₁,h₂,_⟩,hs⟩,hp⟩ := hs
  have ha := castLo h₁
  have he := castHi h₂
  have hg : Icc (point s.lo) (point s.hi) ⊆ Icc (0:ℝ) 2 :=
    Icc_subset_Icc (point_nn _) (he.trans hb)
  have hc : Continuous (tent k l) := by unfold tent;fun_prop
  have hf := (hc.const_mul u).continuousOn.integrableOn_Icc
    (a:=point s.lo) (b:=point s.hi) (μ:=volume)
  have hg' := (show Continuous (fun t => v*(t*tent k l t)) by fun_prop).continuousOn.integrableOn_Icc
    (a:=point s.lo) (b:=point s.hi) (μ:=volume)
  rw [←tile_mass hl hs hp hx.le,←tile_first hl hs hp hx.le,←integral_const_mul,
    ←integral_const_mul,←integral_sub hf hg']
  refine setIntegral_mono_on (hf.integrable.sub hg'.integrable)
    ((piece_cont hz _ _).mono hg).integrableOn_Icc measurableSet_Icc fun t ht => ?_
  have ht' := hu t ⟨ha.trans ht.1,ht.2.trans he⟩
  have hn : 0 ≤ tent k l t :=
    mul_nonneg (mul_nonneg (by norm_num) (hat_nn _ _)) (flatHat_nn _ _)
  unfold piece
  change u*tent k l t-v*(t*tent k l t) ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht' hn]

lemma parcels_lower (hi : i ≤ 400) (hc : cap ≤ i) (hl : l ≤ 400)
    (hz : z ∈ Icc (-(3/10)) 10) (hb : fine b ≤ 2)
    (hu : ∀ x ∈ Icc (fine a) (fine b),u-v*x ≤ 1+F x z)
    {ss : List Tile} (hs : ordered k l cap a b last ss=true) :
    u*((mass0 k l ss:ℝ)/common)-v*((mass1 k l ss:ℝ)/common) ≤
      ∫ t in Icc (point last) (√(nodeS i)),piece k l z t := by
  have hn (w y : ℕ) (hy : point y ≤ 2) :
      0 ≤ ∫ t in Icc (point w) (point y),piece k l z t :=
    setIntegral_nonneg measurableSet_Icc (fun _ ht =>
      piece_nn hz k l ⟨(point_nn _).trans ht.1,ht.2.trans hy⟩)
  have hf (w : ℕ) : ContinuousOn (piece k l z) (Icc (point w) (√(nodeS i))) :=
    (piece_cont hz _ _).mono (Icc_subset_Icc (point_nn _) (sortS hi))
  induction ss generalizing last with
  | nil =>
    simp only [mass0,mass1,Int.cast_zero,zero_div,mul_zero,sub_zero]
    exact setIntegral_nonneg measurableSet_Icc (fun _ ht =>
      piece_nn hz k l ⟨(point_nn _).trans ht.1,ht.2.trans (sortS hi)⟩)
  | cons s ss ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hlo,hg⟩,hs⟩ := hs
    have hm := tile_lower hg hl hz hb hu
    simp only [inSpan,Bool.and_eq_true,decide_eq_true_eq] at hg
    have hx := point_le hg.1.1.1.le
    have hy := castCap hg.1.1.2.2.2
    have hcap : √(nodeS cap) ≤ √(nodeS i) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num : (0:ℝ) ≤ 100))
    have he := hy.trans hcap
    have h' := hn last s.lo (hx.trans (he.trans (sortS hi)))
    rw [split_Icc (point_le hlo) (hx.trans he) (hf last),split_Icc hx he (hf s.lo),
      mass0,mass1,Int.cast_add,Int.cast_add,add_div,add_div]
    linarith only [h',hm,ih hs]

end
end XorOpenProblems.PriceTable
