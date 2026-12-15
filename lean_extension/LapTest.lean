module

public import LapConvolution

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

def checkTo (t : ℕ → ℕ × ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => checkTo t k && rootCheck (k+4) (t k).1 && logCheck (k+4) (t k).2

def floorSum (w : ℕ → ℤ) (t : ℕ → ℕ × ℕ) (k : ℕ) :=
  sumInt (fun m => low (m+4) (t m).1 (t m).2 (pairWeight w k m)) (2*k-1)

lemma checkTo_sound {t : ℕ → ℕ × ℕ} {k m : ℕ} (h : checkTo t k = true) (hm : m < k) :
    rootCheck (m+4) (t m).1 = true ∧ logCheck (m+4) (t m).2 = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [checkTo,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl|hv
    · exact ⟨h.1.2,h.2⟩
    exact ih h.1.1 hv

theorem lower_test {k : ℕ} (w : ℕ → ℤ) (t : ℕ → ℕ × ℕ)
    (h : checkTo t (2*k-1) = true) (hp : 0 < floorSum w t k) :
    -(2648/10000) < sieveConstant := by
  by_contra! h₀
  have hc : sieveConstant ≤ targetC := by
    unfold targetC
    linarith only [h₀,Tilt.gamma_upper]
  have he := table.test hc (fun i : Fin k => (w i:ℝ))
    (fun i => rate i) (fun _ => rate_pos _)
  rw [mix_eq] at he
  have hv : (floorSum w t k:ℝ) ≤ 0 := by
    rw [floorSum,sumInt_eq]
    refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (base10:ℝ)) he)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hZ,hL⟩ := checkTo_sound h (Finset.mem_range.mp hm)
    exact node_low _ (by omega) hZ hL
  exact (not_lt_of_ge hv) (Int.cast_pos.mpr hp)

end
end XorOpenProblems.Laplace
