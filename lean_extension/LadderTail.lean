module

public import LadderWitness

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum the error on logarithmic scales. The comparison is one-sided
and permits oscillation at the scale of the stated remainder. -/

def tail (n : ℕ) := 404000*depth (log n)^3/log n
variable {n m : ℕ} {L h η : ℝ}

lemma tail_nn (s : Scale n L h η) : 0 ≤ tail n := by
  have hh : 0 ≤ h := by linarith only [s.deep]
  rw [tail,←s.base,←s.amount]
  exact div_nonneg (by positivity) s.pos.le

lemma tail_dec (s : Scale n L h η) : tail (n^2) ≤ 3/4*tail n := by
  have hl := s.pos
  have hd : depth (2*L) ≤ 11/10*h := by
    rw [s.amount,depth,depth,log_mul (by norm_num) hl.ne']
    linarith only [s.logLarge,Real.log_two_lt_d9]
  have hz : 0 ≤ depth (2*L) := mul_nonneg (by norm_num : (0:ℝ) ≤ 12)
    (log_nonneg (by linarith only [s.one]))
  have hh : 0 ≤ h := by linarith only [s.deep]
  have hc := pow_le_pow_left₀ hz hd 3
  rw [tail,tail,Nat.cast_pow,log_pow,←s.base,←s.amount]
  push_cast
  field_simp
  linarith only [hc,pow_nonneg hh 3]

lemma compare_short (s : Scale n L h η) (hm : n ≤ m) (hh : m ≤ n^2) :
    excess m ≤ excess n+tail n/4 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast s.dim
  have hl : L ≤ log m := by rw [s.base];exact log_le_log hp (Nat.cast_le.mpr hm)
  have ht := log_le_log (hp.trans_le (Nat.cast_le.mpr hm)) (Nat.cast_le.mpr hh)
  rw [Nat.cast_pow,log_pow,←s.base] at ht
  push_cast at ht
  have hx := compare s hm rfl hl (by nlinarith only [ht,show 2 ≤ L by linarith only [s.deep,s.large]])
  rw [tail,←s.base,←s.amount]
  apply (mul_le_mul_iff_right₀ s.pos).mp
  have hu := mul_div_cancel₀ (404000*h^3) s.pos.ne'
  linarith only [hx,hu]

lemma compare_all {N : ℕ} (hN : 2 ≤ N)
    (hs : ∀ n ≥ N,Scale n (log n) (depth (log n)) (width (log n)))
    (hn : N ≤ n) (hm : n ≤ m) : excess m ≤ excess n+tail n := by
  induction hd : m-n using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    have sn := hs n hn
    rcases le_or_gt m (n^2) with h|h
    · linarith only [compare_short sn hm h,tail_nn sn]
    have hx : n < n^2 := by nlinarith only [hN.trans hn]
    have hv := ih (m-n^2) (by omega) (hn.trans hx.le) h.le rfl
    linarith only [hv,compare_short sn hx.le le_rfl,tail_dec sn]

lemma tail_zero : Tendsto tail atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (Real.tendsto_log_atTop.comp logs_top)
  have hh := ht.const_mul (404000*12^3)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [logs_top.eventually (eventually_gt_atTop 0)] with n hn
  change 404000*12^3*(log (log n)^3*exp (-log (log n))) = tail n
  rw [exp_neg,exp_log hn,tail,depth]
  ring

theorem eventual_comparison :
    ∀ᶠ n : ℕ in atTop,∀ m ≥ n,excess m ≤ excess n + tail n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and scale_eventually)
  have hn := (hN N le_rfl).1
  exact (eventually_ge_atTop N).mono fun _ h _ hm =>
    compare_all hn (fun j hj => (hN j hj).2) h hm

end
end XorOpenProblems.Ladder
