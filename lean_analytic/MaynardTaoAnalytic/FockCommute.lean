module

public import MaynardTaoAnalytic.FockCreation

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Commutation away from the created coordinate. No exchange
of unbounded operators is needed. -/
open Set
variable {n : ℕ} {δ b : ℝ}

lemma move_drop (i : Fin (n+1)) (k : Fin n) (p : Space (n+1)) (t : ℝ) :
    dropAt i (move (i.succAbove k) p t) = move k (dropAt i p) t := by
  refine Prod.ext rfl ?_
  ext j
  by_cases h : j = k
  · subst j; simp [dropAt,move]
  simp only [dropAt,move,Function.update_of_ne h,
    Function.update_of_ne (show i.succAbove j ≠ i.succAbove k from
      fun he => h (Fin.succAbove_right_inj.mp he))]

variable (w : Window)

lemma K_create (i : Fin (n+1)) (k : Fin n) (δ : ℝ) (f : State n) :
    K (i.succAbove k) (C w i δ f) = C w i δ (K k f) := by
  ext p
  have hh (t) : (move (i.succAbove k) p t).2 i = p.2 i :=
    Function.update_of_ne (i.ne_succAbove k) _ _
  unfold K C
  simp_rw [hh,move_drop]
  by_cases h : p.2 i ∈ Icc (0:ℝ) δ
  · simp only [indicator_of_mem h,integral_const_mul]
    change (if 0 ≤ p.1 ∧ 0 ≤ p.2 (i.succAbove k) then _ else _) = _
    rw [mul_ite,mul_zero];rfl
  · simp [h]

lemma H_create (i : Fin (n+1)) (δ : ℝ) (f : State n) :
    H (C w i δ f) = fun p => K i (C w i δ f) p + C w i δ (H f) p := by
  ext p
  rw [H,Fin.sum_univ_succAbove _ i]
  simp_rw [K_create]
  by_cases h : p.2 i ∈ Icc (0:ℝ) δ <;> simp [C,h,H,Finset.mul_sum]

lemma R_create (i : Fin (n+1)) (δ : ℝ) (f : State n) :
    R (C w i δ f) = fun p => X i (C w i δ f) p + C w i δ (R f) p := by
  ext p
  by_cases h : p.2 i ∈ Icc (0:ℝ) δ <;> simp [C,X,R,h,rad_dropAt i p,add_mul]; ring

lemma X_create (i : Fin (n+1)) (k : Fin n) (δ : ℝ) (f : State n) :
    X (i.succAbove k) (C w i δ f) = C w i δ (X k f) := by
  ext p
  by_cases h : p.2 i ∈ Icc (0:ℝ) δ <;> simp [C,X,dropAt,h]; ring

private lemma double_succ {i j : Fin (n+2)} {a c : Fin (n+1)}
    (ha : i.succAbove a = j) (hc : j.succAbove c = i) (k : Fin n) :
    i.succAbove (a.succAbove k) = j.succAbove (c.succAbove k) := by
  unfold Fin.succAbove at *
  split_ifs at * <;> simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

lemma drop_put {i j : Fin (n+2)} {a c : Fin (n+1)}
    (ha : i.succAbove a = j) (hc : j.succAbove c = i) (p : Space (n+1)) (t : ℝ) :
    dropAt j (put i p t) = put c (dropAt a p) t := by
  refine Prod.ext rfl ?_
  ext k
  refine c.succAboveCases ?_ ?_ k
  · simp only [dropAt,put,hc,Fin.insertNth_apply_same]
  · intro l
    simp only [dropAt,put,← double_succ ha hc,Fin.insertNth_apply_succAbove]

lemma D_create {i j : Fin (n+2)} {a c : Fin (n+1)}
    (ha : i.succAbove a = j) (hc : j.succAbove c = i) (δ : ℝ) (f : State (n+1)) :
    D w i δ (C w j δ f) = C w a δ (D w c δ f) := by
  ext p
  have he (t) : (put i p t).2 j = p.2 a := by simp only [← ha,put,Fin.insertNth_apply_succAbove]
  unfold D C
  simp_rw [he,drop_put ha hc]
  by_cases h : p.2 a ∈ Icc (0:ℝ) δ
  · simp only [indicator_of_mem h,← integral_const_mul]
    congr 1;ext;ring
  · simp [h]

end
end MaynardTaoAnalytic.Fock
