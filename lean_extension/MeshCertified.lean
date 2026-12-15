module

public import MeshReal

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The checked entries give the hypotheses on all rows and columns,
including the constant extensions. -/
variable {i j : ℕ}

lemma hor_real (i : ℕ) : Below (B i) (H i) := by
  refine ⟨fun j => (bounds i j).2.2.1,fun j _ => ?_⟩
  rcases le_or_gt (j+1) 400 with hj|hj
  · have he := (checks (min_le_right i 400) hj).2.2.2.2.2.1 (Nat.succ_pos _)
    rw [Nat.add_sub_cancel] at he
    have hv := Nat.cast_le (α:=ℝ) |>.mpr he
    push_cast at hv
    unfold B H decode
    linarith only [hv]
  have hh := (bounds i (j+1)).2.2.1
  rw [H_final i (by omega : 400 ≤ j+1)] at hh
  rw [H_final i (by omega : 400 ≤ j+1),H_final i (by omega : 400 ≤ j),
    H_final i (by omega : 400 ≤ j+2)]
  linarith only [hh]

lemma ver_real (j : ℕ) : Below (fun i => C i j) (fun i => B i j) 400 := by
  refine ⟨fun i => (bounds i j).2.1,fun i hi => ?_⟩
  have h₁ : i+1 < 400 := by omega
  have he := (checks h₁.le (min_le_right j 400)).2.2.2.2.2.2.1 ⟨Nat.succ_pos _,h₁⟩
  rw [c_clamp,b_clamp,b_clamp,b_clamp,Nat.add_sub_cancel] at he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast at hv
  simp only [B,C,decode,min_eq_left h₁.le,min_eq_left (by omega : i≤400),
    min_eq_left (by omega : i+2≤400)]
  linarith only [hv]

lemma B_cap (i : ℕ) (hj : 400 ≤ j) : B i j = B i 400 := by
  rw [B,B,bx,bx,min_eq_right hj,min_self]

lemma first_column (j : ℕ) :
    C 0 j = B 0 j ∧ 0 ≤ B 0 j ∧ B 0 (j+1) ≤ B 0 j ∧ B 1 j ≤ B 0 j := by
  have he := (checks (by decide : 0 ≤ 400) (min_le_right j 400)).2.2.2.2.2.2.2 rfl
  have hc : bx 0 (min j 400+1) = bx 0 (j+1) := by
    rw [bx,bx,show min (min j 400+1) 400=min (j+1) 400 by omega]
  rw [hc,c_clamp,b_clamp,b_clamp] at he
  obtain ⟨ha,hb,hc',hd⟩ := he
  have h₀ : (100000000:ℝ) ≤ bx 0 j := by exact_mod_cast hb
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hc'
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr hd
  simp only [B,C,decode,min_eq_left (by decide : 0 ≤ 400),min_eq_left (by decide : 1 ≤ 400)]
  exact ⟨by rw [ha],by linarith only [h₀],by linarith only [h₁],by linarith only [h₂]⟩

theorem regular_table : Guard H B C := by
  refine ⟨?_,?_,?_,H_price,H_nn,fun _ hi j => H_zero hi j,fun _ _ hj => H_final _ hj,
    ?_,hor_real,ver_real,funext (fun j => (first_column j).1),fun j => (first_column j).2.1,
    antitone_nat_of_succ_le (fun j => (first_column j).2.2.1),
    fun j => (first_column j).2.2.2⟩
  · intro i j
    obtain ⟨ha,hb,hc,hd⟩ := bounds i j
    exact ⟨(ha.trans hb).trans hc,hd⟩
  · intro i j
    obtain ⟨ha,hb,hc,hd⟩ := bounds i j
    exact ⟨ha.trans hb,hc.trans hd⟩
  · intro i j
    obtain ⟨ha,hb,hc,hd⟩ := bounds i j
    exact ⟨ha,(hb.trans hc).trans hd⟩
  intro i j hj
  rw [C,C,cx,cx,min_eq_right hj,min_self]

end
end XorOpenProblems.PriceTable
