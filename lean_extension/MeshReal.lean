module

public import MeshRawCheck
public import MeshNodes

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Convert the checked integer inequalities to the regularity,
boundary and curvature conditions on the interpolants. -/
def decode (n : ℕ) := ((n:ℝ)-100000000)/100000000
def H (i j : ℕ) := decode (hx (min i 400) j)
def B (i j : ℕ) := decode (bx (min i 400) j)
def C (i j : ℕ) := decode (cx (min i 400) j)

variable {i j : ℕ}

lemma checks (hi : i ≤ 400) (hj : j ≤ 400) :
    (70000000 ≤ cx i j ∧ cx i j ≤ bx i j ∧ bx i j ≤ hx i j ∧ hx i j ≤ 1100000000) ∧
    (min 400 (j+1)*100000000 ≤ min 400 (j+1)*hx i j+4480000000) ∧
    (i=0 ∨ 300 ≤ i → 100000000 ≤ hx i j) ∧
    (i=400 → hx i j=100000000) ∧
    (j=400 → hx i j=border i) ∧
    (0 < j → 2*bx i j+hx i (j-1)+hx i (j+1) ≤ 4*hx i j) ∧
    (0 < i ∧ i < 400 → 2*cx i j+bx (i-1) j+bx (i+1) j ≤ 4*bx i j) ∧
    (i=0 → cx i j=bx i j ∧ 100000000 ≤ bx i j ∧ bx 0 (j+1) ≤ bx i j ∧ bx 1 j ≤ bx i j) := by
  have h := bounds_ok i j (Nat.zero_le i) (Nat.lt_succ_of_le hi) hj
  simp only [goodNode,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa only [and_assoc] using h

lemma h_clamp (i j : ℕ) : hx i (min j 400) = hx i j := by
  simp only [hx,min_assoc,min_self]
lemma b_clamp (i j : ℕ) : bx i (min j 400) = bx i j := by
  simp only [bx,min_assoc,min_self]
lemma c_clamp (i j : ℕ) : cx i (min j 400) = cx i j := by
  simp only [cx,min_assoc,min_self]

lemma bounds (i j : ℕ) :
    -(3/10) ≤ C i j ∧ C i j ≤ B i j ∧ B i j ≤ H i j ∧ H i j ≤ 10 := by
  have h := (checks (min_le_right i 400) (min_le_right j 400)).1
  rw [c_clamp,b_clamp,h_clamp] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have ha := Nat.cast_le (α:=ℝ) |>.mpr h₁
  have hb := Nat.cast_le (α:=ℝ) |>.mpr h₂
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h₃
  have hd := Nat.cast_le (α:=ℝ) |>.mpr h₄
  push_cast at ha hd
  unfold B C H decode
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc],by linarith only [hd]⟩

lemma H_price (i j : ℕ) :
    -(56/100) ≤ min (400:ℝ) (j+1)/80*H i j := by
  have h := (checks (min_le_right i 400) (min_le_right j 400)).2.1
  rw [h_clamp,show min 400 (min j 400+1) = min 400 (j+1) by omega] at h
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  unfold H decode
  linarith only [h']

lemma H_nn (i j : ℕ) (hi : i=0 ∨ 300 ≤ i) : 0 ≤ H i j := by
  have h := (checks (min_le_right i 400) (min_le_right j 400)).2.2.1 (by omega)
  rw [h_clamp] at h
  have h' : (100000000:ℝ) ≤ hx (min i 400) j := by exact_mod_cast h
  unfold H decode
  linarith only [h']

lemma H_zero (hi : 400 ≤ i) (j : ℕ) : H i j = 0 := by
  have h := (checks (le_refl 400) (min_le_right j 400)).2.2.2.1 rfl
  rw [h_clamp] at h
  rw [H,min_eq_right hi,h,decode]
  norm_num

lemma H_final (i : ℕ) (hj : 400 ≤ j) : H i j = tip i := by
  have h := (checks (min_le_right i 400) (le_refl 400)).2.2.2.2.1 rfl
  have he : hx (min i 400) j = hx (min i 400) 400 := by
    rw [hx,hx,min_eq_right hj,min_self]
  rw [H,he,h,decode,border,tip]
  split_ifs <;> first | omega | norm_num

end
end XorOpenProblems.PriceTable
