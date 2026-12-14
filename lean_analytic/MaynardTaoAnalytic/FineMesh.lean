module

public import MaynardTaoAnalytic.WideSpan
public import MaynardTaoAnalytic.EqualTail

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Choosing the vertical mesh and controlling the two transfer errors.
Rounding the number of levels up does not affect either estimate. -/
open Topology
variable {n m : ℕ} {H K V δ ε : ℝ}

def levels (n : ℕ) := ⌈(log n)^2⌉₊

structure Fine (n m : ℕ) (K V ε : ℝ) : Prop where
  start : 2 ≤ n
  logLo : 4 ≤ log n
  baseHi : Mk_val n ≤ log n+1
  wide : Wide n
  width : 1 ≤ m
  vertical : (m:ℝ)/n * Mk_val n ≤ V/2
  initial : 2/(n:ℝ) ≤ ε/2 * smallTail n
  drift : 2*K*Mk_val n*penalty m (rho n) ≤ ε/2

lemma mesh_arith (hn : 2 ≤ n) (hl : 4 ≤ log n) (hu : Mk_val n ≤ log n+1)
    (hv : (log n)^4/n ≤ V/2) (he : (log n)^4/n ≤ ε/4) :
    1 ≤ levels n ∧ (levels n:ℝ)/n * Mk_val n ≤ V/2 ∧
    2/(n:ℝ) ≤ ε/2 * smallTail n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hl' : 0 < log n := by linarith
  have hp := norm_pos (show 1 ≤ n by omega)
  have hm : (log n)^2 ≤ (levels n:ℝ) := Nat.le_ceil _
  have hm' : (levels n:ℝ) ≤ 2*(log n)^2 := by
    have hh : (levels n:ℝ) < (log n)^2+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp (by push_cast;nlinarith),?_,?_⟩
  · rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right ?_ hn'.le).trans hv
    refine (mul_le_mul hm' (show Mk_val n ≤ 2*log n by linarith) hp.le (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (log n)^3)]
  rw [smallTail]
  field_simp at he ⊢
  linarith only [he]

lemma mesh_drift (hl : 4 ≤ log n) (hu : Mk_val n ≤ log n+1) (hw : Wide n)
    (hK : 1 ≤ K) (hd : 4*K*(2*(log n*rho n)+4/log n) ≤ ε/2) :
    2*K*Mk_val n*penalty (levels n) (rho n) ≤ ε/2 := by
  have hr := hw.1
  have hl' : 0 < log n := by linarith
  have hm : (log n)^2 ≤ (levels n:ℝ) := Nat.le_ceil _
  have h₁ : 2*K*Mk_val n ≤ 4*K*log n := by
    linarith only [mul_le_mul_of_nonneg_left (by linarith : Mk_val n ≤ 2*log n)
      (by linarith : 0 ≤ K)]
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity) hm
  unfold penalty
  refine (mul_le_mul h₁ (add_le_add le_rfl h₂) (by positivity) (by positivity)).trans
    (le_trans ?_ hd)
  apply le_of_eq
  field_simp

theorem fine_eventually (hK : 1 ≤ K) (hv : 0 < V) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,Fine n (levels n) K V ε := by
  have hp : Tendsto (fun n : ℕ => (log n)^4/n) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (log_pow_decay zero_lt_one)
  have h₁ := ((drift_limit.const_mul 2).add (log_neg_pow 1 one_ne_zero 4)).const_mul (4*K)
  simp only [pow_one,mul_zero,add_zero] at h₁
  filter_upwards [eventually_ge_atTop 2,log_grows.eventually (eventually_ge_atTop 4),
    base_upper,wide_eventually,hp.eventually (Iio_mem_nhds (by positivity : 0 < V/2)),
    hp.eventually (Iio_mem_nhds (by positivity : 0 < ε/4)),
    h₁.eventually (Iio_mem_nhds (by positivity : 0 < ε/2))]
    with n hn hl hu hw hv' he' hd
  obtain ⟨hm,hv'',he''⟩ := mesh_arith hn hl hu (le_of_lt hv') (le_of_lt he')
  exact ⟨hn,hl,hu,hw,hm,hv'',he'',mesh_drift hl hu hw hK (le_of_lt hd)⟩

end
end MaynardTaoAnalytic.Relative.Adapt

