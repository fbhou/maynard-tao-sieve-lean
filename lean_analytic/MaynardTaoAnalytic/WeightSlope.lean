module

public import MaynardTaoAnalytic.Reappend
public import MaynardTaoAnalytic.FiniteAppend

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Variation of the log increment in the marked coefficient. -/
open Set
variable {n : ℕ} {a : Fin (n+1) → ℝ} {B d m T D : ℝ}

def inc {n : ℕ} (a : Fin (n+1) → ℝ) (B : ℝ) := M_var (Fin.snoc a B) - M_var a
def logGain {n : ℕ} (a : Fin (n+1) → ℝ) (d B : ℝ) :=
  log (inc a B / d) - M_var a * (1-1/B)

lemma inc_pos (ha : ∀ i,0 < a i) (hb : 0 < B) : 0 < inc a B := by
  rw [inc,sub_pos,← M_var_snoc_zero (fun i => (ha i).le)]
  exact strict_coord_mono_all
    (Fin.lastCases (by simp) (fun i => by simpa using (ha i).le))
    (Fin.lastCases (by simpa using hb.le) (fun i => by simp))
    ⟨Fin.last _,by simpa using hb⟩

lemma lastJ_lower (ha : ∀ i,0 < a i) (hb : 0 < B) :
    M_var (Fin.snoc a B)*inc a B ≤ lastJ ha hb := by
  have h := weighted_deletion_ineq_pos ha hb
  unfold inc lastJ
  rw [mul_comm (B^2)]
  exact (div_le_iff₀ (by positivity : 0 < B^2)).mp h

lemma excess_pos (ha : ∀ i,0 < a i) (hb : 0 < B) :
    0 ≤ excess (M_var (Fin.snoc a B)) (inc a B) (lastJ ha hb) := by
  have hi := inc_pos ha hb
  have ht : 0 < M_var (Fin.snoc a B) :=
    (M_var_nonneg _).trans_lt (sub_pos.mp hi)
  rw [excess,sub_nonneg,le_div_iff₀ (by positivity),one_mul]
  exact lastJ_lower ha hb

lemma inc_deriv (ha : ∀ i,0 < a i) (hb : 0 < B) :
    HasDerivAt (inc a) (lastJ ha hb / B^2) B := by
  let j := Fin.last (n+1)
  have h := (hellmann_feynman_partial (positive_snoc ha hb) j).1
  have hs : HasDerivAt (fun x : ℝ => x-B) 1 B := (hasDerivAt_id B).sub_const B
  rw [← sub_self B] at h
  have he := HasDerivAt.comp (h:=fun x => x-B) B h hs
  have h₁ : HasDerivAt (fun x : ℝ => M_var (Fin.snoc a x))
      (J_func j (Fhat (positive_snoc ha hb))) B := by
    rw [mul_one] at he
    refine he.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    congr 1;ext i
    refine Fin.lastCases ?_ ?_ i
    · unfold j;rw [Fin.snoc_last,Function.update_self,Fin.snoc_last];ring
    · intro l;unfold j
      rw [Fin.snoc_castSucc,Function.update_of_ne (Fin.castSucc_ne_last l),Fin.snoc_castSucc]
  rw [lastJ,mul_div_cancel_left₀ _ (by positivity : B^2 ≠ 0)]
  exact h₁.sub_const (M_var a)

def slope (ha : ∀ i,0 < a i) (hb : 0 < B) :=
  (inc a B + M_var (Fin.snoc a B)*excess (M_var (Fin.snoc a B)) (inc a B) (lastJ ha hb))/B^2

lemma slope_nonneg (ha : ∀ i,0 < a i) (hb : 0 < B) : 0 ≤ slope ha hb :=
  div_nonneg (add_nonneg (inc_pos ha hb).le
    (mul_nonneg (M_var_nonneg _) (excess_pos ha hb))) (sq_nonneg _)

lemma logGain_deriv (ha : ∀ i,0 < a i) (hb : 0 < B) (hd : 0 < d) :
    HasDerivAt (logGain a d) (slope ha hb) B := by
  have hi := inc_pos ha hb
  have ht : 0 < M_var (Fin.snoc a B) := (M_var_nonneg _).trans_lt (sub_pos.mp hi)
  have h₁ := ((inc_deriv ha hb).div_const d).log (div_pos hi hd).ne'
  have h₂ := (hasDerivAt_const B (1:ℝ)).div (hasDerivAt_id B) hb.ne'
  have h₃ := h₁.sub ((h₂.const_sub 1).const_mul (M_var a))
  convert h₃ using 1
  · rfl
  · simp only [slope,excess,id_eq]
    field_simp
    unfold inc;ring

lemma logGain_mono (ha : ∀ i,0 < a i) (hd : 0 < d) :
    MonotoneOn (logGain a d) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun _ h => (logGain_deriv ha h hd).continuousAt.continuousWithinAt
  · exact fun _ h => (logGain_deriv ha (interior_subset h) hd).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(logGain_deriv ha (interior_subset hx) hd).deriv]
  exact slope_nonneg _ _

end
end MaynardTaoAnalytic.Relative

