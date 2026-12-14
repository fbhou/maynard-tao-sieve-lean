module

public import MaynardTaoAnalytic.WeightSlope

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Losses at the preceding and following unit steps. -/
open Set Finset
variable {n : ℕ} {a : Fin (n+1) → ℝ} {N T D b ε : ℝ}

lemma marked_units (ha : ∀ i,0 < a i) (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S,a i = 1) :
    ((S.card:ℝ)+1)*lastJ ha zero_lt_one ≤ M_var (Fin.snoc a 1) := by
  let u : Fin (n+2) → ℝ := Fin.snoc a 1
  let U := insert (Fin.last (n+1)) (S.map Fin.castSuccEmb)
  have hu : ∀ i ∈ U,u i = 1 := by
    intro i hi
    rcases mem_insert.mp hi with h|h
    · simp [u,h]
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    simp [u,hS j hj]
  have hc : U.card = S.card+1 := by
    unfold U
    rw [card_insert_of_notMem,card_map]
    simp only [Finset.mem_map,Fin.castSuccEmb_apply,not_exists,not_and]
    exact fun i _ => Fin.castSucc_ne_last i
  have h := Append.unit_budget (positive_snoc ha zero_lt_one) (Fin.last (n+1))
    (by rw [Fin.snoc_last]) U hu
  simp only [hc,Nat.cast_add,Nat.cast_one] at h
  simpa only [lastJ,one_pow,one_mul] using h

lemma unit_cap (ha : ∀ i,0 < a i) (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S,a i = 1) :
    ((S.card:ℝ)+1)*inc a 1 ≤ 1 := by
  have h := weighted_unit_addition_le (fun i => (ha i).le) S hS
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity),mul_comm] at h
  exact h

lemma unit_extension (ha : ∀ i,0 < a i) (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S,a i = 1)
    (hb : 0 < b) :
    M_var (Fin.snoc (Fin.snoc a b) 1) ≤ M_var (Fin.snoc a b) + 1/((S.card:ℝ)+1) := by
  have hu : ∀ i ∈ S.map Fin.castSuccEmb,Fin.snoc (α:=fun _ => ℝ) a b i = 1 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simp [hS j hj]
  have h := weighted_unit_addition_le (fun i => (positive_snoc ha hb i).le) _ hu
  rw [card_map,Nat.cast_add,Nat.cast_one] at h
  linarith

lemma marked_excess (ha : ∀ i,0 < a i) (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S,a i = 1)
    (hN : N = (S.card:ℝ)+1) (ht : T = M_var (Fin.snoc a 1)) (hD : D = inc a 1)
    (h : 1/2 ≤ N*D) :
    excess T D (lastJ ha zero_lt_one) ≤ 2*(1-N*D) := by
  have hp : 0 < D := hD.symm ▸ inc_pos ha zero_lt_one
  have ht0 : 0 < T := by
    rw [ht];exact (M_var_nonneg _).trans_lt (sub_pos.mp (inc_pos ha zero_lt_one))
  have hn : 0 < N := by rw [hN];positivity
  have h₁ : N*lastJ ha zero_lt_one ≤ T := by rw [hN,ht];exact marked_units ha S hS
  have h₂ : N*D ≤ 1 := by rw [hN,hD];exact unit_cap ha S hS
  have he : lastJ ha zero_lt_one/(T*D) ≤ 1/(N*D) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  have h₃ : 1/(N*D) ≤ 1+2*(1-N*D) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂)]
  unfold excess;linarith

lemma unit_heavy (ha : ∀ i,0 < a i) (hb : 1 ≤ b) :
    inc a 1*qThresh (M_var a) b ≤ inc a b := by
  have hb0 := zero_lt_one.trans_le hb
  have h₁ := inc_pos ha zero_lt_one
  have h₂ := inc_pos ha hb0
  have h := logGain_mono ha h₁ (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one) hb0 hb
  rw [logGain,logGain,div_self h₁.ne',log_one,one_div_one,sub_self,mul_zero,sub_zero,
    sub_nonneg,Real.le_log_iff_exp_le (div_pos h₂ h₁),le_div_iff₀ h₁] at h
  rw [qThresh,ite_eq_left hb0,mul_comm,show -M_var a*(b⁻¹-1) = M_var a*(1-1/b) by ring]
  exact h

end
end MaynardTaoAnalytic.Relative

