module

public import BridgeFinite
public import Tilt
public import MaynardTaoAnalytic.IncrementRate

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A uniform finite-dimensional implication using the exact inserted
weight. No higher-level second difference or limiting coefficient is assumed. -/

open Real
variable {n : ℕ} {N m g q : ℝ}

structure Scales (n : ℕ) (N m : ℝ) : Prop where
  dim : N = (↑(n+2:ℕ):ℝ)
  norm : m = Mk_val (n+2)
  size : 100 ≤ log N
  many : 100 * log N ^ 2 ≤ N
  lower : log N - 1 ≤ m
  upper : m ≤ log N + 1
  step : 1/2 ≤ N*(m-Mk_val (n+1))

lemma scale_limit :
    ∀ᶠ n : ℕ in atTop,Scales n (↑(n+2:ℕ):ℝ) (Mk_val (n+2)) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp Rates.increment_rate
  have he := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_add_atTop_nat 2)).eventually Gap.scale_eventually
  filter_upwards [he,(tendsto_add_atTop_nat 2).eventually Relative.base_upper,
    eventually_ge_atTop J] with n hh hu hj
  let N := (↑(n+2:ℕ):ℝ)
  obtain ⟨hL,hN,hw,_⟩ := hh
  change 1000 ≤ log N at hL
  change (log N)^12 ≤ N at hN
  have ht := Tilt.all_dimensions (show 0 < n+2 by omega)
  have hi := (hJ (n+1) (by omega)).2
  have hl : (log N)^3 ≤ (log N)^12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨rfl,rfl,by linarith,?_,by linarith,hu,?_⟩
  · change 100*log N^2 ≤ N
    nlinarith only [hl,hN,mul_le_mul_of_nonneg_right hL (sq_nonneg (log N)),sq_nonneg (log N)]
  have h : 1-N*(Mk_val (n+2)-Mk_val (n+1)) ≤ width (log N) := hi
  change width (log N) ≤ 1/10000 at hw
  linarith only [h,hw]

lemma Scales.large (hs : Scales n N m) :
    4 ≤ N ∧ 1 ≤ m ∧ 8*m*log N ≤ N ∧ 8*(m*log N+73) ≤ N^2 := by
  have hl := hs.size
  have h := hs.many
  have hu := mul_le_mul_of_nonneg_right hs.upper (by linarith : 0 ≤ log N)
  have hn : 4 ≤ N := by nlinarith
  have hm : 1 ≤ m := by linarith [hs.lower]
  exact ⟨hn,hm,by nlinarith,by nlinarith⟩

lemma precision {δ a : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1/N)
    (hN : 4 ≤ N) (hQ : 1/q ≤ log N)
    (hm : 0 < m) (ha : 8*(m*log N+73) ≤ N^2)
    (h : (1-8*δ^2)*a ≤ m/q+72) :
    a ≤ m/q+73 := by
  have hn : 0 < N := by linarith
  have hb : δ^2*N^2 ≤ 1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg hδ₀ hn.le) ((le_div_iff₀ hn).mp hδ)
  have hc : 0 < 1-8*δ^2 := by
    have hh : 16 ≤ N^2 := by nlinarith
    nlinarith only [hb,mul_le_mul_of_nonneg_left hh (sq_nonneg δ)]
  have hz : 8*(m/q+73) ≤ N^2 := by
    rw [show m/q = m*(1/q) by ring]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hQ hm.le]) ha
  apply le_of_mul_le_mul_left _ hc
  linarith only [hb,h,mul_le_mul_of_nonneg_left hz (sq_nonneg δ)]

theorem scale_bound (hs : Scales n N m) (hG : g = gap n)
    (ht : Stable n q) (hQ : 1/q ≤ log N) :
    log (m/g) ≤ m/q+log N+74 := by
  have hq : 0 < q := ht.choose
  have hq1 := stable_le ht
  have hi := hs.step
  obtain ⟨hN,hm,hsize,ha⟩ := hs.large
  have hg : 0 < g := by rw [hG];exact gap_pos n
  have hm0 : 0 < m := by linarith
  have hN0 : 0 < N := by linarith
  rcases le_or_gt (2*N^2*g) m with hsmall|hbig
  · let k := (n+2)^2
    have hk : (k:ℝ) = N^2 := by rw [hs.dim];unfold k;push_cast;rfl
    obtain ⟨hx,hy,hz⟩ := power_ratios hN hm0 (by linarith [hs.size]) hsize hk
      (Mk_val_nonneg (n+1)) hi hg hsmall
    have hh : missed n k (m-g) ≤ 1/N := by
      rw [missed,←hs.dim]
      exact hz
    have hd : 0 ≤ missed n k (m-g) := by
      have hl := (Mk_val_nonneg _).trans_lt hx
      have hj := Mk_val_nonneg (n+1)
      unfold missed
      positivity
    have h₀ : missed n k (m-g) ≤ 1/4 := hh.trans
      (one_div_le_one_div_of_le (by norm_num) hN)
    have h₁ := finite_test ht hs.norm hG hx k hy (by linarith) (by nlinarith)
    have h₂ := precision hd hh hN hQ hm0 ha h₁
    have h₃ := harmonicSum_le_one_add_log (n+1)
    rw [←hs.dim] at h₃
    have h₄ := log_le_log (div_pos hm0 hg) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    linarith only [h₂,h₃,h₄]
  have h₁ : m/g ≤ 2*N^2 := (div_le_iff₀ hg).mpr hbig.le
  have h₂ := log_le_log (div_pos hm0 hg) h₁
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),Real.log_pow] at h₂
  have h₃ : m ≤ m/q := (le_div_iff₀ hq).mpr (mul_le_of_le_one_right hm0.le hq1)
  norm_num at h₂
  linarith only [h₂,h₃,hs.lower,Real.log_two_lt_d9]

end
end XorOpenProblems.Bridge
