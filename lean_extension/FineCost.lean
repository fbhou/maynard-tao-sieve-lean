module

public import KyScale
public import LadderLimit

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform comparison of the centered norm on a fixed multiplicative
interval. Only the existence of the inverse-logarithm coefficient is
used, with no information on its value or on the differences. -/
variable {ε k y a t : ℝ}

lemma center_nn {j : ℕ} (hj : 0 < j) :
    0 ≤ Mk_val j-log j-sieveConstant := by
  linarith only [sieveConstant_spec.2.2 j hj]

lemma fixed_shift (c : ℝ) :
    Tendsto (fun j : ℕ => (log j+c)*(Mk_val j-log j-sieveConstant))
      atTop (𝓝 Ladder.beta) := by
  have h := Ladder.coefficient_limit.add
    ((sieveConstant_spec.2.1.sub_const sieveConstant).const_mul c)
  rw [sub_self,mul_zero,add_zero] at h
  exact h.congr fun _ => (add_mul _ _ _).symm

lemma relative_count (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n in atTop,∀ j : ℕ,1/2 ≤ ratio (dim n) k j →
      mid n*(Mk_val j-mid n+log (1+k)-log (ratio (dim n) k j)) ≤ ε := by
  let c := log (2*(1+k))+1
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((fixed_shift c).eventually
    (gt_mem_nhds (lt_add_of_pos_right Ladder.beta (by positivity : 0 < ε/2))))
  have hh := (tendsto_add_atTop_nat 3).eventually ((fixed_shift (-1)).eventually
    (lt_mem_nhds (sub_lt_self Ladder.beta (by positivity : 0 < ε/2))))
  filter_upwards [hh,dim_top.eventually (eventually_gt_atTop (2*(1+k)*J))] with n hn hn'
  intro j hj
  have hp := dim_pos n
  have hj' : dim n ≤ 2*(1+k)*j := by
    rw [ratio,le_div_iff₀ hp] at hj
    linarith only [hj]
  have hJj : J < j := Nat.cast_lt (α:=ℝ) |>.mp
    ((mul_lt_mul_iff_right₀ (by positivity : 0 < 2*(1+k))).mp (hn'.trans_le hj'))
  have hj₀ : 0 < j := by omega
  have hx : 0 < (j:ℝ) := by positivity
  have hlog : mid n ≤ log j+c := by
    have h := Real.log_le_log hp hj'
    rw [log_mul (by positivity) hx.ne'] at h
    unfold c
    exact (Ladder.universal_top (n:=n+3) (by omega)).trans
      (show log (dim n)+1 ≤ _ by linarith only [h])
  have h₀ := mul_le_mul_of_nonneg_right hlog (center_nn hj₀)
  have h₁ := mul_le_mul_of_nonneg_right (Ladder.lower_norm (n+3) (by omega))
    (center_nn (by omega : 0 < n+3))
  have h₂ := hJ j hJj.le
  rw [ratio,log_div (by positivity) hp.ne',log_mul (by positivity) hx.ne']
  unfold dim mid at *
  linarith only [hn,h₀,h₁,h₂]

lemma deform (ha : 0 < a) (hy : 0 < y) :
    1-y+a*log y ≤ (1-a)^2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [log_div hy.ne' ha.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a _ 1,mul_div_cancel₀ _ ha.ne'] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) ha.le]

end
end XorOpenProblems.Transition
