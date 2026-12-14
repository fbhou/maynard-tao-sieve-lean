module

public import MaynardTaoAnalytic.SquareBounds

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Cancellation of the factors that vanish on the coordinate
faces. The test itself never divides by a vanishing factor. -/
open Set

lemma drop_recip {z a b c : ℝ} (h : a*z ≤ b)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 1 ≤ c*a) : z ≤ c*b := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,mul_le_mul_of_nonneg_right hc hb]

lemma uncost {z a s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : z*cost s*cost t ≤ a^2) :
    z*s*(1-s)^4*t*(1-t)^4 ≤ a^2*density s*density t := by
  have h₁ := density_pos (Ioo_subset_Icc_self hs)
  have h₂ := density_pos (Ioo_subset_Icc_self ht)
  rw [cost,cost] at h
  field_simp at h
  linarith only [h]

namespace Witness

variable {s t z : ℝ}

lemma core_inner (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) (1/2)) (hh : s+t ≤ 1)
    (h : z*cost s*cost t ≤ centered rawKernel s t^2) :
    (1-s)^4*z ≤ s*density s*coreWeighted.ev s t := by
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
  have h₁ := density_pos (Ioo_subset_Icc_self hs)
  have h₂ := density_pos (Ioo_subset_Icc_self ht')
  rw [core_fact (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht') hh] at h
  have ha : (1-t)^4*((1-s)^4*z) ≤ s*density s*core.ev s t^2*t*density t := by
    apply le_of_mul_le_mul_left _ (mul_pos hs.1 ht.1)
    linarith only [uncost hs ht' h]
  rw [core_weight,uv]
  have hs0 := hs.1
  have ht0 := ht.1
  exact (drop_recip ha (pow_pos (sub_pos.mpr ht'.2) _) (by positivity)
    (u4 (Ioo_subset_Icc_self ht))).trans_eq (by ring)

lemma core_min (hs : s ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioo (0:ℝ) (1/2))
    (h : z*cost s*cost t ≤ centered rawKernel s t^2) :
    z ≤ V.ev s*coreWeighted.ev s t := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
  have hh := core_inner hs' ht (by linarith [hs.2,ht.2]) h
  have h₁ := density_pos (Ioo_subset_Icc_self hs')
  have h₂ := density_pos (Ioo_subset_Icc_self ht')
  have hs0 := hs.1
  have ht0 := ht.1
  have hu : 0 ≤ s*density s*coreWeighted.ev s t := by rw [core_weight,uv];positivity
  rw [uv]
  exact (drop_recip hh (pow_pos (sub_pos.mpr hs'.2) _) hu
    (u4 (Ioo_subset_Icc_self hs))).trans_eq (by ring)

lemma rim_inner (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (1/2:ℝ) 1) (hh : 1 < s+t)
    (h : z*cost s*cost t ≤ centered rawKernel s t^2) :
    s*z ≤ density s*rimWeighted.ev s t := by
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have h₁ := density_pos (Ioo_subset_Icc_self hs)
  have h₂ := density_pos (Ioo_subset_Icc_self ht')
  rw [rim_fact (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht') hh] at h
  have ha : t*(s*z) ≤ density s*rim.ev s t^2*density t := by
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos (sub_pos.mpr hs.2) 4)
      (pow_pos (sub_pos.mpr ht.2) 4))
    linarith only [uncost hs ht' h]
  rw [rim_weight,V1,Certificate.RP.ev_mul,dval]
  exact (drop_recip ha ht'.1 (by positivity) (u_right (Ioo_subset_Icc_self ht))).trans_eq (by ring)

lemma rim_max (hs : s ∈ Ioo (1/2:ℝ) 1) (ht : t ∈ Ioo (1/2:ℝ) 1)
    (h : z*cost s*cost t ≤ centered rawKernel s t^2) :
    z ≤ V1.ev s*rimWeighted.ev s t := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have h₁ := density_pos (Ioo_subset_Icc_self hs')
  have h₂ := density_pos (Ioo_subset_Icc_self ht')
  have h₃ := u_nn (sub_nonneg.mpr ht.2.le)
  have hh := rim_inner hs' ht (by linarith [hs.1,ht.1]) h
  have hu : 0 ≤ density s*rimWeighted.ev s t := by rw [rim_weight,u1v];positivity
  rw [V1,Certificate.RP.ev_mul,dval]
  exact (drop_recip hh hs'.1 hu (u_right (Ioo_subset_Icc_self hs))).trans_eq (by ring)

lemma gram_inner (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo s 1)
    (h : z*cost s*cost t ≤ gram.ev t s^2) :
    (1-s)^4*z ≤ density s*gramWeighted.ev s t := by
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans ht.1,ht.2⟩
  have h₁ := density_pos (Ioo_subset_Icc_self hs)
  have h₂ := density_pos (Ioo_subset_Icc_self ht')
  rw [gram_fact] at h
  have ha : t*((1-s)^4*z) ≤ s*(shortened.ev t s^2*density s*density t) := by
    apply le_of_mul_le_mul_left _ (mul_pos hs.1 (pow_pos (sub_pos.mpr ht.2) 4))
    linarith only [uncost hs ht' h]
  rw [gram_weight]
  apply le_of_mul_le_mul_left _ ht'.1
  linarith only [ha,mul_le_mul_of_nonneg_right (strip_bound ht.1.le ht.2.le)
    (show 0 ≤ shortened.ev t s^2*density s*density t by positivity)]

end Witness

end
end MaynardTaoAnalytic.Quartic

