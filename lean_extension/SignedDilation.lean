module

public import SignedScale

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An all-dimensional dilation modulus for each upper eigenfunction.
It is independent of the distance from the lower spectral threshold. -/
open Bridge
variable {n : ℕ} {lam r : ℝ} {f : CSimplex (n+2)}

lemma inward_jump (hf : Above lam f) (hr : 1/2 ≤ r) (hr' : r < 1) :
    mass (inward r (extSimplex f)-extSimplex f) ≤ 516*(↑(n+2:ℕ):ℝ)*(1-r) := by
  have hp : 0 < r := by linarith
  have h := scaled_L2 hf Finset.univ hr hr'
  rw [Finset.card_univ,Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  rw [mass,scale_integral hp,mass]
  apply congrArg (r^(n+2) * ·)
  apply integral_congr_ae
  filter_upwards with x
  have he : move Finset.univ r x = r • x := by ext; simp [move]
  simp only [Function.comp_apply,Pi.sub_apply,inward,inv_smul_smul₀ hp.ne',he]
  ring

lemma inward_dist (hf : Above lam f) (hr : 1/2 ≤ r) (hr' : r < 1)
    (hp : 0 < r) :
    ‖Bridge.shrink hp hr'.le f - toL2 f‖^2 ≤ 516*(↑(n+2:ℕ):ℝ)*(1-r) := by
  have h₁ := ((inward_fit (ext_fit f) hp).widen hr'.le).trial
  have h₂ := (ext_fit f).trial
  have h₃ := fit_sub ((inward_fit (ext_fit f) hp).widen hr'.le) (ext_fit f)
  have hd : h₃.trial.lift = Bridge.shrink hp hr'.le f-toL2 f := by
    apply Lp.ext
    filter_upwards [h₁.ae,h₂.ae,h₃.trial.ae,
        Lp.coeFn_sub (Bridge.shrink hp hr'.le f) (toL2 f),toL2_ae_eq f] with x hx _ hz he hw
    rw [he,hz,Pi.sub_apply,Pi.sub_apply,hw]
    exact congrArg (· - extSimplex f x) hx.symm
  rw [←hd,← Marked.mass_lift]
  exact inward_jump hf hr hr'

theorem all_dilations (hf : Above lam f) (hr : 0 < r) (hr' : r < 1) :
    ‖Bridge.shrink hr hr'.le f - toL2 f‖^2 ≤ 516*(↑(n+2:ℕ):ℝ)*(1-r) := by
  rcases le_or_gt (1/2) r with ha | ha
  · exact inward_dist hf ha hr' hr
  have h : ‖Bridge.shrink hr hr'.le f‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,shrink_mass,hf.unit,one_pow,mul_one]
    exact pow_le_one₀ hr.le hr'.le
  have hy := norm_sub_le (Bridge.shrink hr hr'.le f) (toL2 f)
  rw [hf.unit] at hy
  have hz : ‖Bridge.shrink hr hr'.le f-toL2 f‖^2 ≤ 2^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  push_cast
  exact hz.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

theorem overlap (hf : Above lam f) (hr : 0 < r) (hr' : r < 1) :
    1 + r^(n+2) - 516*(↑(n+2:ℕ):ℝ)*(1-r) ≤
    2 * ⟪Bridge.shrink hr hr'.le f,toL2 f⟫ := by
  have h := all_dilations hf hr hr'
  rw [norm_sub_sq_real,shrink_mass,hf.unit] at h
  linarith only [h]

end
end XorOpenProblems.Signed
