module

public import MaynardTaoAnalytic.KernelPartition
public import MaynardTaoAnalytic.KernelCenter
public import MaynardTaoAnalytic.AreaIdentities

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Summation rules for the polynomial majorants on all pieces. -/
open Set Relative

variable {h : Binary}

lemma sheet_bound (hr : R2 h) (hs : ∀ x y,h x y=h y x)
    {a b c d : Unary} (ha : R1 a) (hb : R1 b) (hc : R1 c) (hd : R1 d)
    (p : ∀ x ∈ Ioo (0:ℝ) (1/2),(∫ y in Icc (0:ℝ) (1/2),h x y) ≤ a x)
    (q : ∀ x ∈ Ioo (1/2:ℝ) 1,(∫ y in Icc 0 (1-x),h x y) ≤ b x)
    (r : ∀ x ∈ Ioo (0:ℝ) (1/2),(∫ y in Icc (1-x) 1,h x y) ≤ c x)
    (s : ∀ x ∈ Ioo (1/2:ℝ) 1,(∫ y in Icc (1/2:ℝ) 1,h x y) ≤ d x) :
    sheet h ≤ (∫ x in Icc (0:ℝ) (1/2),a x) + 2*(∫ x in Icc (1/2:ℝ) 1,b x) +
      2*(∫ x in Icc (0:ℝ) (1/2),c x) + ∫ x in Icc (1/2:ℝ) 1,d x := by
  have hl : (0:ℝ) ≤ 1/2 := by norm_num
  have hu : (1:ℝ)/2 ≤ 1 := by norm_num
  have hk := rect_add hr hl hu
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : 1-x ∈ Icc (1/2) 1 :=
    ⟨by linarith [hx.2],sub_le_self _ hx.1⟩
  have hv : R1 (fun x : ℝ => 1-x) := R1.cont (by fun_prop)
  obtain ⟨he,_,hr₁⟩ := split_rows hr 0 (1/2) (1/2) 1 (fun x => 1-x) hv hm
  rw [cross_flip hr hs] at he
  have hr₂ : IntegrableOn (fun x => ∫ y in Icc 0 (1-x),h x y) (Icc (1/2) 1) :=
    (hr.outInt 1).mono_set (Icc_subset_Icc hl le_rfl)
  have h₁ := open_bound (inner_int hr _ _ _ _) (ha.int _ _) p
  have h₂ := open_bound hr₂ (hb.int _ _) q
  have h₃ := open_bound hr₁ (hc.int _ _) r
  have h₄ := open_bound (inner_int hr _ _ _ _) (hd.int _ _) s
  change rect h 0 1 0 1 ≤ _
  rw [hk,rect_flip hr hs 0 (1/2) 0 1,rect_flip hr hs (1/2) 1 0 1,hk,hk,
    rect_flip hr hs (1/2) 1 0 (1/2),he]
  unfold rect
  linarith only [h₁,h₂,h₃,h₄]

lemma sheet_diag (hr : R2 h) (hs : ∀ x y,h x y=h y x)
    {a : Unary} (ha : R1 a)
    (p : ∀ x ∈ Ioo (0:ℝ) 1,(∫ y in Icc x 1,h x y) ≤ a x) :
    sheet h ≤ 2*∫ x in Icc (0:ℝ) 1,a x := by
  rw [sheet_triangle hr hs]
  have hi := (split_rows hr 0 1 0 1 id (fun ht => ht) (fun _ hx => hx)).2.2
  exact mul_le_mul_of_nonneg_left (open_bound hi (ha.int _ _) p) (by norm_num)

end
end MaynardTaoAnalytic.Quartic

