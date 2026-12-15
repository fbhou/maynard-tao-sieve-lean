module

public import Adjacent
public import MaynardTaoAnalytic.OddSpectrum

@[expose] public section

/-!
# Propagation over a finite window of dimensions

The argument does not require a numerical lower bound on any gap.
Following the project convention, index j means dimension j+2.
-/
namespace XorOpenProblems.Face
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap
noncomputable section

def gapDeficit (j : ℕ) := 1 - (↑(j+2:ℕ):ℝ) * gap j

def incrementDeficit (j : ℕ) :=
  1 - (↑(j+2:ℕ):ℝ) * (Mk_val (j+2) - Mk_val (j+1))

def variation (j : ℕ) :=
  (↑(j+3:ℕ):ℝ) * (gap j - gap (j+1)) - 2*incrementDeficit (j+1)

def charge (j : ℕ) :=
  4 * incrementDeficit (j+1) + (1 / (↑(j+2:ℕ):ℝ))^2

theorem deficit_bounds (j : ℕ) :
    0 < incrementDeficit j ∧ incrementDeficit j ≤ gapDeficit j ∧ gapDeficit j < 1 := by
  have h : 0 < gap j ∧ gap j ≤ Mk_val (j+2) - Mk_val (j+1) ∧
      Mk_val (j+2) - Mk_val (j+1) < 1 / (↑(j+2:ℕ):ℝ) := spectralGap_Mk_lt_inv j
  have hj : 0 < (↑(j+2:ℕ):ℝ) := by positivity
  unfold gapDeficit incrementDeficit
  refine ⟨sub_pos.mpr ?_, sub_le_sub_left (mul_le_mul_of_nonneg_left h.2.1 hj.le) _, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hj).mp h.2.2
  · exact sub_lt_self _ (mul_pos hj h.1)

theorem squares (j : ℕ) :
    gapDeficit (j+1)^2 + variation j ^ 2 ≤
      (1 - (↑(j+3:ℕ):ℝ) * gap j)^2 + 4*incrementDeficit (j+1) := by
  have h := adjacent_gap j
  dsimp only at h
  unfold gapDeficit variation incrementDeficit
  have hk : (0:ℝ) ≤ 2 * (↑(j+3:ℕ):ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h hk]

theorem one_step (j : ℕ) :
    gapDeficit (j+1)^2 + variation j ^ 2 ≤ gapDeficit j ^ 2 + charge j := by
  have hb := deficit_bounds j
  have ha : 0 ≤ gapDeficit j := hb.1.le.trans hb.2.1
  have hw : 0 < gap j ∧ gap j ≤ Mk_val (j+2) - Mk_val (j+1) ∧
      Mk_val (j+2) - Mk_val (j+1) < 1 / (↑(j+2:ℕ):ℝ) := spectralGap_Mk_lt_inv j
  have he : 1 - (↑(j+3:ℕ):ℝ) * gap j = gapDeficit j - gap j := by
    unfold gapDeficit
    push_cast
    ring
  have h := squares j
  rw [he] at h
  have hu := pow_le_pow_left₀ hw.1.le (hw.2.1.trans hw.2.2.le) 2
  unfold charge
  linarith only [h,hu,mul_nonneg ha hw.1.le]

theorem window (start len : ℕ) :
    gapDeficit (start+len)^2 +
      (∑ i ∈ Finset.range len, variation (start+i)^2) ≤
    gapDeficit start ^ 2 + ∑ i ∈ Finset.range len, charge (start+i) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih,one_step (start+len)]

theorem window_lower (start len : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : gapDeficit start ^ 2 + ∑ i ∈ Finset.range len, charge (start+i) ≤ c^2) :
    (1-c) / (↑(start+len+2:ℕ):ℝ) ≤ gap (start+len) := by
  have hs : 0 ≤ ∑ i ∈ Finset.range len, variation (start+i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : gapDeficit (start+len)^2 ≤ c^2 :=
    (le_add_of_nonneg_right hs).trans ((window start len).trans h)
  have hd : gapDeficit (start+len) ≤ c := by nlinarith only [hq,hc]
  rw [div_le_iff₀ (by positivity)]
  unfold gapDeficit at hd
  linarith only [hd]

end
end XorOpenProblems.Face

