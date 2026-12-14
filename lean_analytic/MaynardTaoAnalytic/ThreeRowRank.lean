module

public import MaynardTaoAnalytic.CoerciveLift

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Only the two scalar coefficients need a compactness argument.
No convergence of lifts is required. -/
open Set

variable {F G : Ternary}

lemma deficit_polynomial (hf : S3 F) (hg : S3 G) (a b : ℝ) :
    deficit (mix3 a b F G) (mix3 a b F G) =
      a^2*deficit F F+2*a*b*deficit F G+b^2*deficit G G := by
  have ha : S3 (multiple a F) := hf.scale a
  have hb : S3 (multiple b G) := hg.scale b
  rw [mix3,deficit_sum ha hb,deficit_scale,deficit_scale,deficit_scale,
    deficit_sym hf ha,deficit_sym hf hb,deficit_sym hg hb,
    deficit_scale,deficit_scale,deficit_scale,deficit_sym hg hf]
  ring

def diamond : Set (ℝ × ℝ) := (Icc (-1) 1 ×ˢ Icc (-1) 1) ∩ {p | |p.1|+|p.2|=1}
lemma diamond_compact : IsCompact diamond :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq (by fun_prop) continuous_const)

lemma diamond_mem {a b : ℝ} (h : |a|+|b|=1) : (a,b) ∈ diamond := by
  exact ⟨⟨abs_le.mp (by linarith [abs_nonneg b]),abs_le.mp (by linarith [abs_nonneg a])⟩,h⟩

theorem rank_three_rows (hf : S3 F) (hg : S3 G) :
    ∃ a b : ℝ,(a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ deficit (mix3 a b F G) (mix3 a b F G) := by
  obtain ⟨q,hq⟩ := certified_profile
  let P := fun p : ℝ × ℝ => deficit (mix3 p.1 p.2 F G) (mix3 p.1 p.2 F G)
  have hc : Continuous P := by
    unfold P
    simp_rw [deficit_polynomial hf hg];fun_prop
  have hn : diamond.Nonempty := ⟨(1,0),diamond_mem (by norm_num)⟩
  obtain ⟨p,hp,hm⟩ := diamond_compact.exists_isMaxOn hn hc.continuousOn
  have hnz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! hu
    have he : |p.1|+|p.2|=1 := hp.2
    simp [hu.1,hu.2] at he
  refine ⟨_,_,hnz,?_⟩
  change 0 ≤ P p
  by_contra! h
  have ht : 0 < -P p / 60000000 := by linarith
  obtain ⟨a,b,hab,hb⟩ := approximate_rank hq hf hg (Real.sqrt_pos.mpr ht)
  rw [Real.sq_sqrt ht.le] at hb
  have hh : P (a,b) ≤ P p := hm (diamond_mem hab)
  change -30000000 * (-P p/60000000) ≤ P (a,b) at hb
  linarith only [h,hh,hb]

end
end MaynardTaoAnalytic.Quartic

