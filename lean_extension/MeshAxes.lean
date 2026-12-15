module

public import MeshChord

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Read the coordinate restrictions of each rational interval.
This also handles the constant extension of the last column. -/

def point (n : ℕ) := (n:ℝ)/D
def fine (n : ℕ) := (n:ℝ)/V
lemma D_pos : (0:ℝ) < D := by norm_num [D]
lemma V_pos : (0:ℝ) < V := by norm_num [V]
lemma common_pos : (0:ℝ) < common := by norm_num [common,D]
lemma point_nn (n : ℕ) : 0 ≤ point n := div_nonneg (Nat.cast_nonneg _) D_pos.le
lemma fine_nn (n : ℕ) : 0 ≤ fine n := div_nonneg (Nat.cast_nonneg _) V_pos.le

variable {i j k l d : ℕ} {s : Tile} {t : ℝ}

lemma point_le (h : i ≤ j) : point i ≤ point j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) D_pos.le

lemma fine_le (h : i ≤ j) : fine i ≤ fine j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) V_pos.le

lemma castLo {x : ℕ} (h : i*D ≤ x*V) : fine i ≤ point x :=
  (div_le_div_iff₀ V_pos D_pos).mpr (by exact_mod_cast h)

lemma castHi {x : ℕ} (h : x*V ≤ i*D) : point x ≤ fine i :=
  (div_le_div_iff₀ D_pos V_pos).mpr (by exact_mod_cast h)

lemma castCap (h : 100*i^2 ≤ j*D^2) : point i ≤ √(nodeS j) := by
  rw [le_sqrt (point_nn _) (baseS _),point,nodeS,div_pow,div_le_div_iff₀ (pow_pos D_pos 2) (by norm_num)]
  · rw [mul_comm]
    exact_mod_cast h

lemma axis_le {a b d : ℕ} (h : a*i^d ≤ b*D^d) : a*(point i)^d ≤ (b:ℝ) := by
  rw [point,div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos D_pos _)]
  exact_mod_cast h

lemma axis_ge {a b d : ℕ} (h : b*D^d ≤ a*i^d) : (b:ℝ) ≤ a*(point i)^d := by
  rw [point,div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos D_pos _)]
  exact_mod_cast h

lemma axis_inc {a b d : ℕ} (h : b*D^d ≤ a*i^d+D^d) :
    (b:ℝ) ≤ a*(point i)^d+1 := by
  rw [point,div_pow,←mul_div_assoc,div_add_one (pow_pos D_pos d).ne',
    le_div_iff₀ (pow_pos D_pos _)]
  exact_mod_cast h

lemma valS (h : sGood k s = true) (ht : t ∈ Icc (point s.lo) (point s.hi)) :
    hat k (100*t^2) = constS k s.sl + (signS s.sl:ℝ)*t^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (point_nn _) ht.1 2)
    (by norm_num : (0:ℝ)≤100)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((point_nn _).trans ht.1) ht.2 2)
    (by norm_num : (0:ℝ)≤100)
  unfold sGood at h
  split at h
  next hL =>
    obtain ⟨h₀,h₃⟩ := of_decide_eq_true h
    have ha := axis_inc h₀
    have hb := axis_le h₃
    push_cast at ha hb
    rw [hat_right (by linarith) (by linarith),constS,signS,ite_eq_left hL,ite_eq_left hL]
    push_cast;ring
  next hL =>
    obtain ⟨h₀,h₃⟩ := of_decide_eq_true h
    have ha := axis_ge h₀
    have hb := axis_le h₃
    push_cast at ha hb
    rw [hat_left (by linarith) (by linarith),constS,signS,ite_eq_right hL,ite_eq_right hL]
    push_cast;ring

lemma valP (hl : l ≤ 400) (h : pGood l s = true)
    (ht : t ∈ Icc (point s.lo) (point s.hi)) :
    flatHat l (80*t^3) = constP l s.pl + (signP l s.pl:ℝ)*t^3 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (point_nn _) ht.1 3)
    (by norm_num : (0:ℝ)≤80)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((point_nn _).trans ht.1) ht.2 3)
    (by norm_num : (0:ℝ)≤80)
  unfold pGood at h
  split at h
  next hL =>
    obtain ⟨h₀,h₃⟩ := of_decide_eq_true h
    have ha := axis_inc h₀
    have hb := axis_le h₃
    have hh : (l:ℝ) ≤ 400 := by exact_mod_cast hl
    push_cast at ha hb
    rw [flat_same l (by linarith : 80*t^3≤400),hat_right (by linarith) (by linarith),
      constP,signP,ite_eq_left hL,ite_eq_left hL]
    push_cast;ring
  next hL =>
    obtain ⟨h₀,h₃⟩ := of_decide_eq_true h
    have ha := axis_ge h₀
    push_cast at ha
    rw [constP,signP,ite_eq_right hL,ite_eq_right hL]
    by_cases he : l=400
    · subst l
      push_cast at ha
      rw [flatHat,ite_eq_left rfl,min_eq_left (le_trans
        (by linarith : 1 ≤ 80*t^3+1-400) (le_max_right _ _))]
      simp
    have hb := axis_le (h₃.resolve_left he)
    push_cast at hb
    rw [flatHat,ite_eq_right he,hat_left (by linarith) (by linarith),
      ite_eq_right he,ite_eq_right he]
    push_cast;ring

end
end XorOpenProblems.PriceTable
