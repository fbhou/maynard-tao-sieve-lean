module

public import JoinScores

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The sharp logarithmic lower bound. The trial on the short
interval is independent of the trial used on the rest. -/
variable {n : ℕ} {B σ ε : ℝ}

def remainder (n : ℕ) :=
  mid n*(1/Bridge.critical (n+1)-1)+log (sizeGap n)
def trimming (B : ℝ) := log (1+2*B)-log (2*B)

lemma trimming_bound (hb : 0 < B) : trimming B ≤ 1/(2*B) := by
  have h : 0 < 2*B := by positivity
  rw [trimming,←log_div (by positivity) h.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  exact le_of_eq (by field_simp;ring)

lemma trimming_zero : Tendsto trimming atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℝ => 2*B) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h)
  · filter_upwards [eventually_gt_atTop 0] with B hb
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  exact (eventually_gt_atTop 0).mono fun _ h => trimming_bound h

lemma active_lower (s : Large B n) (hs : Large σ n)
    (v : Wave n) (hv : v.lost=gap (n+1))
    (hc : mid n*(1-score (mid n+shiftLv n) v.raw (trial σ v)) ≤ ε) :
    -ε-trimming B-2*toll B n ≤ remainder n := by
  have hh := second_perp hv
  have hf := trial_fit hs v
  have he := tested hv (join_fit (Ky.width B n) (short_fit v) hf)
  rw [join_value s _ v.good (short_fit v) hf] at he
  have hw := front_ge s v hv
  rw [segment_zero] at hw
  have hx := front_le s (shiftLv_nonneg n) hh hf
  rw [segment_shift] at hx
  have hy := back_relax s (shiftLv_nonneg n) v.good hf
  rw [both s _ v.good hf] at hc
  have hl := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) s.bpos)
    (le_add_of_nonneg_left (sizeGap_pos n).le)
  unfold remainder trimming
  linarith only [hc,hx,hw,hl,mul_le_mul_of_nonneg_left hy (mid_pos n).le,
    mul_le_mul_of_nonneg_left he (mid_pos n).le]

lemma along_active (he : 0 < ε) :
    ∀ᶠ n in indices,-ε < remainder n := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨B,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (trimming_zero.eventually (gt_mem_nhds he'))).exists
  let σ := ε/200000
  have hs : 0 < σ := by unfold σ;positivity
  choose u v h using upper_pair
  have hp : ∀ᶠ n in indices,TopPair (u n) (v n) := active_indices.mono h
  filter_upwards [hp,(large_positive hb).filter_mono within,(large_positive hs).filter_mono within,
    (toll_zero B).eventually (gt_mem_nhds he') |>.filter_mono within,
    trial_limit hs u v hp (show 33024*σ<ε/4 by unfold σ;linarith)] with n hn h₁ h₂ h₃ h₄
  linarith only [active_lower h₁ h₂ (v n) hn.next h₄,hb',h₃]

theorem lower (he : 0 < ε) : ∀ᶠ n in atTop,-ε < remainder n := by
  have ha := along_active he
  rw [indices,Filter.eventually_inf_principal] at ha
  have hl := past_limit.log (by norm_num : (1:ℝ) ≠ 0)
  rw [log_one] at hl
  filter_upwards [ha,hl.eventually (lt_mem_nhds (neg_lt_zero.mpr he))] with n hn hh
  by_cases hv : Active n
  · exact hn hv
  have hs : sizeGap n=past n := by rw [sizeGap,past,inactive_gap n hv]
  have h := Bridge.critical_spec (n+1)
  have hc : 0 ≤ 1/Bridge.critical (n+1)-1 :=
    sub_nonneg.mpr ((one_le_div h.2.1).mpr h.2.2.1)
  rw [remainder,hs]
  exact hh.trans_le (le_add_of_nonneg_left (mul_nonneg (mid_pos n).le hc))

end
end XorOpenProblems.Transition
