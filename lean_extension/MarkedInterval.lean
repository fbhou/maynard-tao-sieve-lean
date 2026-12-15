module

public import MarkedExact

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The allowed interval has a positive endpoint for every positive core. -/
open XorOpenProblems.Charge
variable {n : ℕ} {u : Fin (n+2) → ℝ} {q : ℝ}

lemma top_trial (hu : ∀ i,0 < u i) :
    ∃ v : CSimplex (n+2), toL2 v=Fhat hu :=
  Low.continuous_eigen hu ((B_const_le_lambda2 hu).trans_lt (lambda2_lt_M_var hu))
    (Fhat_spec hu).2.2

lemma change_last (u : Fin (n+2) → ℝ) (q : ℝ) (f : L2Simplex (n+3)) :
    ⟪f,A_u (Fin.snoc u q) f⟫ =
      ⟪f,A_u (Fin.snoc u 0) f⟫ + q*⟪f,A_op (Fin.last _) f⟫ := by
  rw [inner_A_u_self,inner_A_u_self,inner_A_op_self]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (fun i => (Fin.snoc u 0 :
    Fin (n+3) → ℝ) i * J_func i f)]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,zero_mul,add_zero]

def marginalCost (v : CSimplex (n+2)) (f : CSimplex (n+3)) :=
  ‖toL2 (integrated f) - ⟪toL2 (integrated f),toL2 v⟫ • toL2 v‖^2

def coreCost (u : Fin (n+2) → ℝ) (f : CSimplex (n+3)) :=
  M_var u*‖toL2 f‖^2 - ⟪toL2 f,A_u (Fin.snoc u 0) (toL2 f)⟫

lemma test_line (u : Fin (n+2) → ℝ) (q : ℝ)
    {v : CSimplex (n+2)} (hv : ‖toL2 v‖=1) :
    Test u q v ↔ ∀ f, q*marginalCost v f ≤ coreCost u f := by
  unfold Test
  apply forall_congr'
  intro f
  rw [change_last,Charge.column_pair,real_inner_comm (toL2 (integrated f)) (toL2 v),
      marginalCost,coreCost,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs,
      real_inner_smul_right]
  have hh : ⟪toL2 f,A_op (Fin.last _) (toL2 f)⟫ = ‖toL2 (integrated f)‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_integrated,real_inner_comm]
  rw [hh]
  constructor <;> intro h <;> linarith only [h]

lemma under_each (hu : ∀ i,0 < u i) (hq : 0 < q)
    (he : lambda2 (snoc_positive hu hq)=M_var u) (i : Fin (n+2)) :
    q ≤ u i := by
  by_contra! ht
  let z : Fin (n+3) → ℝ := Fin.snoc u q
  let a : Fin (n+2) → ℝ := Function.update u i q
  let w : Fin (n+3) → ℝ := Fin.snoc a 0
  let σ := Equiv.swap i.castSucc (Fin.last (n+2))
  have hsymm : zeroAt z i.castSucc ∘ σ = w := by
    ext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [σ,zeroAt,w]
    · by_cases hl : l=i
      · subst l
        simp [σ,zeroAt,w,z,a,(Fin.castSucc_ne_last i).symm]
      have hne : l.castSucc ≠ i.castSucc := by simpa using hl
      have hh := Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last l)
      simp [σ,zeroAt,w,z,a,hh,hne]
  have hz : ∀ j,0 ≤ z j := fun j => (snoc_positive hu hq j).le
  have hz0 : ∀ j,0 ≤ zeroAt z i.castSucc j := fun j => by
    unfold zeroAt
    split
    · exact le_rfl
    · exact hz j
  have ha : ∀ j, u j ≤ a j := by
    intro j
    by_cases h : j=i
    · subst j
      simpa [a] using ht.le
    · simp [a,h]
  have halt : M_var u < M_var a :=
    strict_coord_mono_all (fun j => (hu j).le) ha ⟨i,by simpa [a] using ht⟩
  have hw : ∀ j,0 ≤ w j := by
    intro j
    rw [←hsymm]
    exact hz0 _
  have hw0 : zeroAt w (Fin.last _) = w := by
    funext j
    unfold zeroAt
    split
    · next h => rw [h];simp [w]
    · rfl
  have hd : delWeight w (Fin.last _) = a := by
    ext j
    simp [delWeight,w,Fin.succAbove_last_apply]
  have hle : M_var a ≤ B_const z := by
    have heq := M_var_zeroAt hw (Fin.last _)
    rw [hw0,hd] at heq
    rw [←heq,←hsymm,M_var_perm hz0,M_var_zeroAt hz]
    exact M_var_delWeight_le_B_const _ _
  exact halt.not_ge (hle.trans ((B_const_le_lambda2 (snoc_positive hu hq)).trans he.le))

lemma charge_pos (hu : ∀ i,0 < u i) : 0 < charge hu := by
  have h := Real.log_nonneg ((one_le_div (spectralGap_pos hu).1).mpr (gap_le hu))
  exact div_pos (add_pos_of_pos_of_nonneg one_pos h) (cost_pos hu)

def good (u : Fin (n+2) → ℝ) (v : CSimplex (n+2)) : Set ℝ :=
  {q | Test u q v}

lemma interval_of_core (hu : ∀ i,0 < u i) {v : CSimplex (n+2)} (hv : toL2 v=Fhat hu) :
    let k := sSup (good u v)
    (charge hu)⁻¹ ≤ k ∧ (∀ i, k ≤ u i) ∧
      ∀ r : ℝ, Test u r v ↔ r ≤ k := by
  let S := good u v
  have hp := inv_pos.mpr (charge_pos hu)
  have hs : (charge hu)⁻¹ ∈ S :=
    price_test hu hp (inv_mul_cancel₀ (charge_pos hu).ne').le v hv
  have hn : S.Nonempty := ⟨_,hs⟩
  have ht (i : Fin (n+2)) (b : ℝ) (hb : b ∈ S) : b ≤ u i := by
    rcases le_or_gt b 0 with h | h
    · exact h.trans (hu i).le
    exact under_each hu h (test_sufficient hu h hb) i
  have hB : BddAbove S := ⟨u 0,fun _ hb => ht 0 _ hb⟩
  have hvn : ‖toL2 v‖ = 1 := by rw [hv,(Fhat_spec hu).1]
  have hl : Test u (sSup S) v := by
    rw [test_line _ _ hvn]
    intro f
    have haux (r : ℝ) (hr : r ∈ S) := (test_line u r hvn).mp hr f
    rcases (sq_nonneg ‖toL2 (integrated f)-⟪toL2 (integrated f),toL2 v⟫ • toL2 v‖).eq_or_lt with h | h
    · have he : marginalCost v f = 0 := h.symm
      rw [he,mul_zero]
      simpa only [he,mul_zero] using haux _ hs
    · have hp' : 0 < marginalCost v f := h
      apply (le_div_iff₀ hp').mp
      exact csSup_le hn fun r hr => (le_div_iff₀ hp').mpr (haux r hr)
  refine ⟨le_csSup hB hs,fun i => csSup_le hn (ht i),fun r => ⟨fun hr => le_csSup hB hr,?_⟩⟩
  intro hr
  rw [test_line _ _ hvn]
  intro f
  exact (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans ((test_line _ _ hvn).mp hl f)

theorem critical_weight (hu : ∀ i,0 < u i) :
    ∃ k : ℝ, (charge hu)⁻¹ ≤ k ∧ (∀ i,k ≤ u i) ∧
      ∀ (q : ℝ) (hq : 0 < q), lambda2 (snoc_positive hu hq)=M_var u ↔ q ≤ k := by
  obtain ⟨v,hv⟩ := top_trial hu
  obtain ⟨h₁,h₂,h₃⟩ := interval_of_core hu hv
  exact ⟨sSup (good u v),h₁,h₂,fun q hq => (test_iff hu hq hv).symm.trans (h₃ q)⟩

end
end XorOpenProblems.Marked

