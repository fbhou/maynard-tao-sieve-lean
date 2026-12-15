module

public import BridgeWord

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! This estimate controls a signed eigenfunction under a small dilation.
The contribution of incomplete words is independent of the dilation. -/

variable {n : ℕ} {R δ : ℝ}

lemma small_move {f p q : CSimplex n}
    (hp : Ordered p) (hq : Ordered q) (hp3 : ‖toL2 p‖ ≤ 3) (hq3 : ‖toL2 q‖ ≤ 3)
    (hd : ‖toL2 f-toL2 (p-q)‖ ≤ δ) (hR : 0 < R) (h₁ : R ≤ 1) :
    ‖toL2 f-shrink hR h₁ f‖^2 ≤ 8*δ^2+72*(1-R^n) := by
  let D := shrink (n:=n) hR h₁
  have h₀ := (norm_nonneg _).trans hd
  have h : 0 ≤ 1-R^n := sub_nonneg.mpr (pow_le_one₀ hR.le h₁)
  have aux {v : CSimplex n} (hv : Ordered v) (hv' : ‖toL2 v‖ ≤ 3) :
      ‖toL2 v-D v‖^2 ≤ (1-R^n)*3^2 :=
    (ordered_change hR h₁ hv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' 2) h)
  have hs : ‖toL2 (p-q)-D (p-q)‖^2 ≤ 36*(1-R^n) := by
    have he : toL2 (p-q)-D (p-q) = (toL2 p-D p)-(toL2 q-D q) := by
      rw [map_sub,show D (p-q) = D p-D q from shrink_sub hR h₁ _ _]
      abel
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    linarith only [aux hp hp3,aux hq hq3,sq_nonneg (‖toL2 p-D p‖-‖toL2 q-D q‖)]
  let z := p-q
  have ht : ‖toL2 f-D f‖ ≤ 2*δ+‖toL2 z-D z‖ := by
    have hD : ‖D z-D f‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (shrink_dist hR h₁ _ _).trans hd
    linarith only [norm_sub_le_norm_sub_add_norm_sub (toL2 f) (toL2 z) (D f),
      norm_sub_le_norm_sub_add_norm_sub (toL2 z) (D z) (D f),hD,
      show ‖toL2 f-toL2 z‖ ≤ δ from hd]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  unfold z
  linarith only [hs,sq_nonneg (2*δ-‖toL2 (p-q)-D (p-q)‖)]

theorem dilation_overlap {f : CSimplex (n+2)} (hf : ‖toL2 f‖ = 1)
    {lam : ℝ} (hl : 0 < lam) (he : A_u (units (n+2)) (toL2 f) = lam • toL2 f)
    (k : ℕ) (ha : (Mk_val (n+2)/lam)^k ≤ 2) (hb : missed n k lam ≤ 1)
    (hR : 0 < R) (h₁ : R ≤ 1) :
    1 + R^(n+2) - 8*(missed n k lam)^2 - 72*(1-R^(n+2)) ≤
      2 * ⟪shrink hR h₁ f,toL2 f⟫ := by
  obtain ⟨p,q,hp,hq,hp3,hq3,hd⟩ := signed_pair hf hl he k ha hb
  have h := small_move hp hq hp3 hq3 hd hR h₁
  rw [norm_sub_rev,norm_sub_sq_real,shrink_mass,hf] at h
  linarith only [h]

end
end XorOpenProblems.Bridge
