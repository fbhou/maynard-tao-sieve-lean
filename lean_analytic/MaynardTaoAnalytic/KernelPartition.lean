module

public import MaynardTaoAnalytic.QuadraticTest

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Partition by the coordinate half-lines and the antidiagonal.
These equalities are for all locally bounded symmetric real kernels. -/
open Set Relative

def rect (h : Binary) (a b c d : ℝ) :=
  ∫ x in Icc a b,∫ y in Icc c d,h x y

variable {h : Binary}

lemma rect_add (hr : R2 h) {a b u : ℝ} (ha : a ≤ u) (hb : u ≤ b) (c d : ℝ) :
    rect h a b c d = rect h a u c d + rect h u b c d :=
  row_join (f:=fun x => ∫ y in Icc c d,h x y) (hr.int c d) ha hb

lemma rect_flip (hr : R2 h) (hs : ∀ x y,h x y=h y x) (a b c d : ℝ) :
    rect h a b c d = rect h c d a b := by
  refine (swap_rect hr a b c d).trans ?_
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    setIntegral_congr_fun measurableSet_Icc fun y _ => hs _ _

lemma row_cut {f : Unary} {a b u : ℝ} (_ha : a ≤ u) (hb : u ≤ b) :
    (∫ y in Icc a b,if y ≤ u then f y else 0) = ∫ y in Icc a u,f y := by
  have he : (fun y => if y ≤ u then f y else 0) = (Iic u).indicator f := by
    ext y;by_cases hy : y ≤ u <;> simp [hy]
  have hh : Icc a b ∩ Iic u = Icc a u := by ext;simp;grind
  rw [he,setIntegral_indicator measurableSet_Iic,hh]

lemma row_top {f : Unary} {a b u : ℝ} (ha : a ≤ u) :
    (∫ y in Icc a b,if u ≤ y then f y else 0) = ∫ y in Icc u b,f y := by
  have he : (fun y => if u ≤ y then f y else 0) = (Ici u).indicator f := by
    ext y;by_cases hy : u ≤ y <;> simp [hy]
  have hh : Icc a b ∩ Ici u = Icc u b := by ext;simp;grind
  rw [he,setIntegral_indicator measurableSet_Ici,hh]

lemma split_rows (hr : R2 h) (a b c d : ℝ) (u : Unary) (hu : R1 u)
    (ht : ∀ x ∈ Icc a b,u x ∈ Icc c d) :
    rect h a b c d = (∫ x in Icc a b,∫ y in Icc c (u x),h x y) +
      (∫ x in Icc a b,∫ y in Icc (u x) d,h x y) ∧
    IntegrableOn (fun x => ∫ y in Icc c (u x),h x y) (Icc a b) ∧
    IntegrableOn (fun x => ∫ y in Icc (u x) d,h x y) (Icc a b) := by
  have h₀ : R2 (fun x y => if y ≤ u x then h x y else 0) :=
    fun hx hy => bIf (hr hx hy) (BFn.const _) (measurableSet_le hy.meas (hu hx).meas)
  have h₁ : R2 (fun x y => if u x ≤ y then h x y else 0) :=
    fun hx hy => bIf (hr hx hy) (BFn.const _) (measurableSet_le (hu hx).meas hy.meas)
  have hd : IntegrableOn (fun x => ∫ y in Icc c (u x),h x y) (Icc a b) :=
    (inner_int h₀ a b c d).congr_fun (fun x hx => row_cut (ht x hx).1 (ht x hx).2) measurableSet_Icc
  have he : IntegrableOn (fun x => ∫ y in Icc (u x) d,h x y) (Icc a b) :=
    (inner_int h₁ a b c d).congr_fun (fun x hx => row_top (ht x hx).1) measurableSet_Icc
  refine ⟨?_,hd,he⟩
  rw [← integral_add hd he]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
    row_join (f:=h x) (hr.section₂ x) (ht x hx).1 (ht x hx).2

lemma sheet_triangle (hr : R2 h) (hs : ∀ x y,h x y=h y x) :
    sheet h = 2*∫ x in Icc (0:ℝ) 1,∫ y in Icc x 1,h x y := by
  have h₀ : R2 (fun x y => if y ≤ x then h x y else 0) :=
    fun hx hy => bIf (hr hx hy) (BFn.const _) (measurableSet_le hy.meas hx.meas)
  have hh : (∫ x in Icc (0:ℝ) 1,∫ y in Icc 0 x,h x y) =
      ∫ x in Icc (0:ℝ) 1,∫ y in Icc x 1,h x y := by
    refine Eq.trans ?_ ((swap_rect (f:=fun x y => if y ≤ x then h x y else 0) h₀ 0 1 0 1).trans ?_)
    · exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
        (row_cut (f:=h x) hx.1 hx.2).symm
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [row_top hy.1]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ => hs x y
  have hk := (split_rows hr 0 1 0 1 id (fun ht => ht) (fun _ hx => hx)).1
  change rect h 0 1 0 1 = _
  simp only [id_eq,hh] at hk;rw [hk,two_mul]

lemma cross_flip (hr : R2 h) (hs : ∀ x y,h x y=h y x) :
    (∫ x in Icc (0:ℝ) (1/2),∫ y in Icc (1/2) (1-x),h x y) =
      ∫ x in Icc (1/2:ℝ) 1,∫ y in Icc 0 (1-x),h x y := by
  have h₀ : R2 (fun x y => if x+y ≤ 1 then h x y else 0) :=
    fun hx hy => bIf (hr hx hy) (BFn.const _) (measurableSet_le (hx.meas.add hy.meas) measurable_const)
  refine Eq.trans ?_ ((swap_rect (f:=fun x y => if x+y ≤ 1 then h x y else 0) h₀ 0 (1/2) (1/2) 1).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [add_comm x _,← le_sub_iff_add_le]
    exact (row_cut (f:=h x) (show 1/2 ≤ 1-x by linarith [hx.2]) (sub_le_self _ hx.1)).symm
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  simp only [← le_sub_iff_add_le]
  rw [row_cut (sub_nonneg.mpr hy.2) (by linarith [hy.1] : 1-y ≤ 1/2)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ => hs x y

end
end MaynardTaoAnalytic.Quartic

