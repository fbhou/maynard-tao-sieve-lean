module

public import MeshTangent

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The translated grid at a node is a convex combination of four
shifted entries. The last column absorbs every larger displacement. -/
variable {x : ℝ} {i j k : ℕ}

def hat (k : ℕ) (x : ℝ) := max 0 (1-|x-k|)
def flatHat (j : ℕ) (x : ℝ) :=
  if j=400 then min 1 (max 0 (x+1-400)) else hat j x

lemma hat_nn (k : ℕ) (x : ℝ) : 0 ≤ hat k x := le_max_left _ _
lemma flatHat_nn (k : ℕ) (x : ℝ) : 0 ≤ flatHat k x := by
  unfold flatHat
  split
  · exact le_min zero_le_one (le_max_left _ _)
  exact hat_nn k x

@[fun_prop] lemma hat_cont (k : ℕ) : Continuous (hat k) := by unfold hat;fun_prop
@[fun_prop] lemma flatHat_cont (k : ℕ) : Continuous (flatHat k) := by
  unfold flatHat;split <;> fun_prop

lemma hat_left (hx : (k:ℝ) ≤ x) (hy : x ≤ k+1) :
    hat k x = k+1-x := by
  rw [hat,abs_of_nonneg (sub_nonneg.mpr hx),max_eq_right (by linarith)]
  ring

lemma hat_right (hx : x ≤ k) (hy : (k:ℝ) ≤ x+1) :
    hat k x = x+1-k := by
  rw [hat,abs_of_nonpos (sub_nonpos.mpr hx),max_eq_right (by linarith)]
  ring

lemma hat_low (hx : x+1 ≤ k) : hat k x = 0 := by
  rw [hat,max_eq_left]
  linarith only [hx,neg_le_abs (x-k)]

lemma hat_high (hx : (k:ℝ)+1 ≤ x) : hat k x = 0 := by
  rw [hat,max_eq_left]
  linarith only [hx,le_abs_self (x-k)]

lemma flat_same (k : ℕ) (hx : x ≤ 400) : flatHat k x = hat k x := by
  unfold flatHat
  split
  next h =>
    subst k
    rw [hat]
    push_cast
    rw [abs_of_nonpos (by linarith : x-400 ≤ 0),min_eq_right
      (max_le zero_le_one (by linarith)),show x+1-400=1- -(x-400) by ring]
  rfl

lemma two_hats (f : ℕ → ℝ) (hx : x ∈ Icc (k:ℝ) (k+1)) (hk : k < i) :
    (∑ j ∈ Finset.range (i+1),hat j x*f j) = mix (x-k) (f k) (f (k+1)) := by
  have h₀ : ({k,k+1} : Finset ℕ) ⊆ Finset.range (i+1) := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rw [Finset.mem_range];omega
  rw [← Finset.sum_subset h₀ (by
    intro r _ hr
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
    rcases le_or_gt r k with h|h
    · have he : (↑(r+1:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (by omega)
      push_cast at he
      rw [hat_high (he.trans hx.1),zero_mul]
    have he : (↑(k+2:ℕ):ℝ) ≤ r := Nat.cast_le.mpr (by omega)
    push_cast at he
    rw [hat_low (by linarith only [hx.2,he] : x+1 ≤ r),zero_mul])]
  rw [Finset.sum_insert (by simp),Finset.sum_singleton,hat_left hx.1 hx.2,
    hat_right (k:=k+1) (by simpa using hx.2) (by push_cast;linarith only [hx.1])]
  unfold mix;push_cast;ring

lemma split_axis (hx : 0 ≤ x) (hy : x ≤ i) (hi : 0 < i) :
    ∃ k : ℕ,k < i ∧ x ∈ Icc (k:ℝ) (k+1) := by
  rcases hy.eq_or_lt with he|he
  · refine ⟨i-1,by omega,?_⟩
    rw [he,Nat.cast_sub hi,Nat.cast_one]
    exact ⟨by linarith,by linarith⟩
  exact ⟨idx x,(Nat.floor_lt (le_max_right x 0)).mpr
    (by rwa [max_eq_left hx]),idx_mem hx⟩

end
end XorOpenProblems.PriceTable
