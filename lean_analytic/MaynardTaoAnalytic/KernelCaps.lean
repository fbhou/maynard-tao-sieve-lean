module

public import MaynardTaoAnalytic.KernelEstimate

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Summing the four interaction estimates and the Gram estimate.
The square tests include the coordinate axes by integration. -/
open Set Certificate
namespace Witness

lemma integrate_cap {f g : Unary} {l r A C k : ℝ} (hf : R1 f) (hg : R1 g) (hk : 0 < k)
    (hh : ∀ y ∈ Ioo l r,k*f y ≤ C*g y)
    (hi : (∫ y in Icc l r,g y) = k*A) :
    (∫ y in Icc l r,f y) ≤ C*A := by
  have h := open_bound ((hf.int _ _).const_mul k) ((hg.int _ _).const_mul C) hh
  rw [integral_const_mul,integral_const_mul,hi] at h
  apply le_of_mul_le_mul_left _ hk
  linarith only [h]

theorem interaction_test : UpperTest (centered rawKernel) ((22/100:ℝ)^2) := by
  intro h hr hs hm
  have h₁ := cuts_correct small_core (by decide)
  have h₂ := cuts_correct long_core (by decide)
  have h₃ := cuts_correct low_rim (by decide)
  have h₄ := cuts_correct high_rim (by decide)
  norm_num at h₁ h₂ h₃ h₄
  refine (sheet_bound (a:=(aLeft*V).ev) (b:=(aRight*RP.X*D).ev) (c:=(bLeft*D).ev)
    (d:=(bRight*V1).ev) hr hs (R1.cont (RP.cont _)) (R1.cont (RP.cont _))
    (R1.cont (RP.cont _)) (R1.cont (RP.cont _)) ?_ ?_ ?_ ?_).trans ?_
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
    rw [RP.ev_mul,mul_comm]
    refine integrate_cap (g:=coreWeighted.ev x) (k:=1) (hr.section₂ x)
      (R2.section₂ (f:=coreWeighted.ev) coreWeighted.reg x) zero_lt_one ?_
      (by rw [one_mul];exact core_full x)
    intro y hy;rw [one_mul]
    exact core_min hx hy (hm x hx' y ⟨hy.1,by linarith [hy.2]⟩)
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
    rw [RP.ev_mul,RP.ev_mul,RP.ev_X,dval,mul_assoc,mul_comm]
    refine integrate_cap (g:=coreWeighted.ev x) (hr.section₂ x)
      (R2.section₂ (f:=coreWeighted.ev) coreWeighted.reg x)
      (pow_pos (sub_pos.mpr hx.2) 4) ?_ (core_short hx.2.le)
    intro y hy
    exact core_inner hx' ⟨hy.1,by linarith [hy.2,hx.1]⟩ (by linarith [hy.2])
      (hm x hx' y ⟨hy.1,by linarith [hy.2,hx'.1]⟩)
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
    rw [RP.ev_mul,dval,mul_comm]
    refine integrate_cap (g:=rimWeighted.ev x) (hr.section₂ x)
      (R2.section₂ (f:=rimWeighted.ev) rimWeighted.reg x)
      hx.1 ?_ (rim_short (Ioo_subset_Icc_self hx'))
    intro y hy
    exact rim_inner hx' ⟨by linarith [hy.1,hx.2],hy.2⟩ (by linarith [hy.1])
      (hm x hx' y ⟨by linarith [hy.1,hx.2],hy.2⟩)
  · intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
    rw [RP.ev_mul,mul_comm]
    refine integrate_cap (g:=rimWeighted.ev x) (k:=1) (hr.section₂ x)
      (R2.section₂ (f:=rimWeighted.ev) rimWeighted.reg x) zero_lt_one ?_
      (by rw [one_mul];exact rim_full x)
    intro y hy;rw [one_mul]
    exact rim_max hx hy (hm x hx' y ⟨by linarith [hy.1],hy.2⟩)
  simp only [RP.ev_mul,RP.ev_X]
  linarith only [h₁,h₂,h₃,h₄]

theorem gram_test {K : Binary}
    (hk : ∀ s ∈ Ioo (0:ℝ) 1,∀ t ∈ Ioo (0:ℝ) s,K s t=gram.ev s t) :
    UpperTest K ((32/100:ℝ)^2) := by
  intro h hr hs hm
  have hu := cuts_correct gram_triangle (by decide)
  norm_num at hu
  refine (sheet_diag (a:=(gArea*D).ev) hr hs (R1.cont (RP.cont _)) ?_).trans ?_
  · intro x hx
    rw [RP.ev_mul,dval,mul_comm]
    refine integrate_cap (g:=gramWeighted.ev x) (hr.section₂ x)
      (R2.section₂ (f:=gramWeighted.ev) gramWeighted.reg x)
      (pow_pos (sub_pos.mpr hx.2) 4) ?_ (gram_short (Ioo_subset_Icc_self hx))
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hy.1,hy.2⟩
    have h₁ := hm y hy' x hx
    rw [hk y hy' x ⟨hx.1,hy.1⟩,hs y x,mul_right_comm] at h₁
    exact gram_inner hx hy h₁
  simp only [RP.ev_mul]
  linarith only [hu]

end Witness

end
end MaynardTaoAnalytic.Quartic

