module

public import MaynardTaoAnalytic.ScaledCap

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! When the slope and gain are small, almost all the energy
lies in the unperturbed prefix. A separate bound on the deletion
surplus then gives the one-step lower estimate. -/
open MaynardTaoAnalytic.Append (total)
variable {N h : ℕ} {v : Fin h → ℝ} {a L ε δ V t : ℝ}

lemma share_lower (hn : 2 ≤ N) (hl : 2 ≤ L) (hv : ∀ i,0<v i)
    (he : 0 < ε) (he' : ε ≤ 1/8) (ha : 1 ≤ a)
    (hg : gain N L v a ≤ ε/4) (ht : tax N L v a ≤ L*(ε/4)) :
    1-ε/2 ≤ (N:ℝ)*marked N (tail N L v a)/value N L v a := by
  have hn' : 1 ≤ N := by omega
  have hl' : 0 < L := by linarith
  have hb := base_pos hn' hl'
  have hs := scale_pos hn' hl' (zero_lt_one.trans_le ha)
  have hp : 0 < value N L v a :=
    (norm_pos hn').trans_le (prefix_Mk_le (fun i => (tail_pos hv hs i).le))
  have hu : base N L*value N L v a ≤ L + L*(ε/4) := by
    have hx := gain_nonneg hv hs
    rw [gain_eq hn',scale] at hg hx
    have hy : 0 ≤ base N L*value N L v a-L := by
      apply nonneg_of_mul_nonneg_right _ (zero_lt_one.trans_le ha)
      linarith only [hx]
    linarith only [hg,he.le,mul_le_mul_of_nonneg_right ha hy,
      mul_le_mul_of_nonneg_right hl he.le]
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hb
  unfold tax at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1-ε/2),
    mul_nonneg hl'.le (sq_nonneg ε)]

lemma good_unit (hn : 2 ≤ N) (hl : 2 ≤ L) (hv : ∀ i,0<v i)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hd : δ ≤ ε) (hu : Uniform ε δ)
    (hm : L ≤ Mk_val (N-1)) (hp : 1/L ≤ δ)
    (ha : 1 ≤ a) (hg : gain N L v a ≤ ε/4) (ht : tax N L v a ≤ L*(ε/4))
    (hv' : value N L v a ≤ 4*L) (hc : 4*L*defect N L v a ≤ δ) :
    ∀ b : ℝ,0 < b →
      (1-3*ε)*qThresh (value N L v a) b ≤ (N:ℝ)*addGain N (tail N L v a) b := by
  have hl' : 0 < L := by linarith
  have hs := scale_pos (by omega : 1 ≤ N) hl' (zero_lt_one.trans_le ha)
  have hb := tail_pos hv hs
  have h₁ : L ≤ total (N-1) (tail N L v a) := hm.trans (prefix_Mk_le (fun i => (hb i).le))
  have h₂ := defect_nn hn hv hs
  have h₃ := share_lower hn hl hv he he' ha hg ht
  have h₄ : 2*defect N L v a ≤ ε := by
    linarith only [hc,hd,h₂,mul_le_mul_of_nonneg_right hl h₂]
  have h₅ := (mul_le_mul_of_nonneg_right hv' h₂).trans hc
  apply (marked_spec hn hb).lower hu (by linarith)
    ((one_div_le_one_div_of_le hl' h₁).trans hp) _ h₅
  change 1-ε ≤ (N:ℝ)*(value N L v a-total (N-1) (tail N L v a))
  unfold defect surplus at h₄
  linarith only [h₃,h₄]

end
end MaynardTaoAnalytic.Relative.Adapt

