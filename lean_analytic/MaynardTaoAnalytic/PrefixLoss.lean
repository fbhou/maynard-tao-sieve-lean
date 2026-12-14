module

public import MaynardTaoAnalytic.SaturatedStep
public import MaynardTaoAnalytic.RelativeUpper

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Pair the two adjacent unit-step losses at a fixed reference
index. Their sums telescope when the prefix length varies. -/
open Finset
open MaynardTaoAnalytic.Append (step total)
variable {n h : ℕ} {b : Fin h → ℝ} {z ε : ℝ}

def loss (z : ℝ) (n : ℕ) (b : Fin h → ℝ) := 1-z*step n b
def pairLoss (z : ℝ) (n : ℕ) (b : Fin h → ℝ) := loss z n b+loss z (n+1) b
def addGain (n : ℕ) (b : Fin h → ℝ) (t : ℝ) := total n (Fin.snoc b t)-total n b

lemma loss_nonneg (hb : ∀ i,0 < b i) (hz : z ≤ n+1) :
    0 ≤ loss z n b := by
  obtain ⟨hp,hq⟩ := Append.step_bound n (fun i => (hb i).le)
  rw [le_div_iff₀ (by positivity)] at hq
  unfold loss;linarith [mul_le_mul_of_nonneg_right hz hp]

lemma pairLoss_nonneg (hb : ∀ i,0 < b i) (hz : z ≤ n+1) :
    0 ≤ pairLoss z n b :=
  add_nonneg (loss_nonneg hb hz) (loss_nonneg hb (by push_cast;linarith))

lemma addGain_nonneg (n : ℕ) (hb : ∀ i,0 < b i) {t : ℝ} (ht : 0 < t) :
    0 ≤ addGain n b t := by
  unfold addGain total Append.list
  rw [Fin.append_snoc]
  let u := Append.list n b
  have hu := Append.list_nonneg n (fun i => (hb i).le)
  change 0 ≤ M_var_any (Fin.snoc u t)-M_var_any u
  rw [sub_nonneg,← M_var_any_snoc_zero hu]
  exact M_var_any_mono (Fin.lastCases (by simp) (fun i => by simpa using hu i))
    (Fin.lastCases (by simpa using ht.le) (fun i => by simp [u]))

lemma snoc_comm {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i,0 < u i)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    M_var_any (Fin.snoc (Fin.snoc u s) t) = M_var_any (Fin.snoc (Fin.snoc u t) s) := by
  let σ := Equiv.swap (Fin.last k).castSucc (Fin.last (k+1))
  let v : Fin (k+2) → ℝ := Fin.snoc (Fin.snoc u t) s
  have hv : ∀ i,0 ≤ v i := by
    intro i;refine Fin.lastCases ?_ ?_ i
    · simpa [v] using hs.le
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [v] using ht.le
    intro l;simpa [v] using (hu l).le
  have he : Fin.snoc (α:=fun _ => ℝ) (Fin.snoc u s) t = v ∘ σ := by
    ext i;refine Fin.lastCases ?_ ?_ i
    · simp [σ,v]
    intro j;refine Fin.lastCases ?_ ?_ j
    · simp [σ,v]
    intro l
    simp only [Function.comp_apply,σ,Equiv.swap_apply_of_ne_of_ne
      (show l.castSucc.castSucc ≠ (Fin.last k).castSucc from
        fun h => Fin.castSucc_ne_last l (Fin.castSucc_injective _ h))
      (Fin.castSucc_ne_last _),v,Fin.snoc_castSucc]
  rw [he];exact M_var_perm hv σ

lemma prefix_two (n : ℕ) (hb : ∀ i,0 < b i) {t : ℝ} (ht : 0 < t) :
    M_var_any (Fin.snoc (Fin.snoc (Append.list n b) 1) t) = total (n+1) (Fin.snoc b t) := by
  rw [snoc_comm (list_pos n hb) zero_lt_one ht]
  have hv : ∀ i,0 ≤ Fin.snoc (α:=fun _ => ℝ) b t i :=
    Fin.lastCases (by simpa using ht.le) (fun i => by simpa using (hb i).le)
  unfold total
  have hh := snoc_unit_prefix n hv
  rw [Fin.append_snoc] at hh
  exact hh

lemma prefix_pair (n : ℕ) (hb : ∀ i,0 < b i) :
    M_var_any (Fin.snoc (Fin.snoc (Append.list n b) 1) 1) = total (n+2) b := by
  rw [prefix_two n hb zero_lt_one]
  unfold total Append.list
  rw [Fin.append_snoc]
  exact snoc_unit_prefix _ (fun i => (hb i).le)

end
end MaynardTaoAnalytic.Relative

