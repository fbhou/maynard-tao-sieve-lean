module

public import MaynardTaoAnalytic.DilationDecay

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A common direction with a length-dependent coefficient.
The rational coefficient also gives a full interval of admissible
exponential rates. -/
open Set Relative
variable {ψ g : ℝ → ℝ} {L σ : ℝ}

lemma Profile.cover_decay (hp : Profile plane ψ) (hL : L ∈ I) :
    Covers 1 ((1+2*plane*(1-L))/(1+2*plane)) (dil ψ L) := by
  have h := plane_pos
  have hl := sub_nonneg.mpr hL.2
  have hd : 0 < 1+2*plane := by positivity
  refine cover_of_error (by positivity) ((div_le_one hd).mpr ?_) (by norm_num)
    (dil_bdd hp.toBFn L) fun f hf => ?_
  · linarith only [mul_nonneg h.le hL.1]
  have he : 1-(1+2*plane*(1-L))/(1+2*plane) = L*(1-size ψ/plane) := by
    field_simp
    linarith only [congrArg (L*·) (hp.mass_exact h)]
  rw [he,mul_assoc]
  exact hp.square_decay hL hf

theorem Profile.sharp_line (hp : Profile plane ψ) (hg : BFn g) (hL : L ∈ I) :
    gain L g ≤ plane/(1+2*plane*(1-L))*(lineTest L (normalized ψ) g)^2 := by
  have hh := line_comparison hg hL.1 (hp.cover_decay hL)
  have h := plane_pos
  have ht := sub_nonneg.mpr hL.2
  have hs := hp.size_pos h
  have he : lineTest L (normalized ψ) g=lineTest L ψ g/√(size ψ) := by
    simp only [lineTest,normalized,div_mul_eq_mul_div,integral_div]
  rw [he,div_pow,sq_sqrt hs.le]
  simp only [zero_mul,sub_self,add_zero] at hh
  refine hh.trans_eq ?_
  rw [show size ψ=plane/(1+2*plane) from
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm];exact hp.mass_exact h)]
  field_simp

lemma planar_exp (hs : σ ≤ log (1+2*plane)) {t : ℝ} (ht : t ∈ I) :
    exp (σ*t) ≤ 1+2*plane*t := by
  have ha := plane_pos
  have h := convexOn_exp.2 (mem_univ σ) (mem_univ 0) ht.1
    (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at h
  rw [mul_comm]
  have hu := (le_log_iff_exp_le (by positivity : 0 < 1+2*plane)).mp hs
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hu ht.1])

theorem Profile.exponential_line (hp : Profile plane ψ) (hg : BFn g) (hL : L ∈ I)
    (hs : σ ≤ log (1+2*plane)) :
    gain L g ≤ plane*exp (-(σ*(1-L)))*(lineTest L (normalized ψ) g)^2 := by
  have hh := plane_pos
  refine (hp.sharp_line hg hL).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [exp_neg,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hh.le
  simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) (planar_exp hs (complement_mem hL))

end
end MaynardTaoAnalytic.Low
