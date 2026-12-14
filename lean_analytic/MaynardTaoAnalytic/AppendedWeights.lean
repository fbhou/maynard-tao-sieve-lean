module

public import MaynardTaoAnalytic.ThresholdRoundingAndCliqueCollapse

@[expose] public section

/-! Quantitative finite-tail estimates for Papers III and IV. -/
namespace MaynardTaoAnalytic

open Set Finset Filter Topology Real
open scoped Classical

lemma prefix_Mk_le {r m : ℕ} {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) :
    Mk_val r ≤ M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) b) := by
  rw [← M_var_any_ones, ← M_var_any_append_zero (m := m) (fun _ => zero_le_one)]
  apply M_var_any_mono
  · intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  · intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hb]

lemma prefix_unit_step {r m : ℕ} {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) :
    let a := Fin.append (fun _ : Fin r => (1 : ℝ)) b
    M_var_any (Fin.snoc a 1) - M_var_any a ≤ 1 / ((r : ℝ) + 1) := by
  intro a
  have ha : ∀ i, 0 ≤ a i := by
    intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [a, hb]
  let S := (univ : Finset (Fin r)).map (Fin.castAddEmb m)
  have hS : ∀ i ∈ S, a i = 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact Fin.append_left _ _ j
  have hcard : S.card = r := by simp [S]
  suffices ∀ {k : ℕ} (v : Fin k → ℝ), (∀ i, 0 ≤ v i) → ∀ U : Finset (Fin k),
      (∀ i ∈ U, v i = 1) →
      M_var_any (Fin.snoc v 1) - M_var_any v ≤ 1 / ((U.card : ℝ) + 1) by
    simpa only [hcard] using this a ha S hS
  intro k v hv U hU
  cases k with
  | zero =>
    have he : Fin.snoc (α := fun _ => ℝ) v 1 = fun _ : Fin 1 => (1 : ℝ) := by
      ext i; refine Fin.lastCases ?_ (fun j => j.elim0) i; exact Fin.snoc_last _ _
    rw [he, M_var_any_ones, Mk_val_one, show M_var_any v = 0 from rfl]
    have heU : U = ∅ := by ext i; exact i.elim0
    simp [heU]
  | succ k => simpa only [M_var_any, Nat.cast_add, Nat.cast_one] using weighted_unit_addition_le hv U hU

lemma snoc_unit_prefix (r : ℕ) {m : ℕ} {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) :
    M_var_any (Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) b) 1) =
    M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) b) := by
  let e : Fin ((r + m) + 1) ≃ Fin ((r + 1) + m) := snocAppendEquiv r m
  have h1 := M_var_any_congr_equiv e (u := Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) b)
    (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
      (fun i => by rw [Fin.append_right]; exact hb i) l)
  rw [← h1]; congr 1; ext l
  simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk]
  refine Fin.lastCases ?_ ?_ l
  · simp [show ¬ (r + m < r) by omega, Fin.append_left]
  · intro j; rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun a => ?_) (fun i => ?_) j
    · simp [Fin.append_left]
    · simp [ne_of_lt i.isLt, Fin.append_right]

/-- Uniform upper bound in the finite-append theorem, for arbitrary tail length.
The exponential factors are evaluated at the original prefix. -/
theorem appended_weights_le {r m : ℕ} {b : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ 1) :
    let a := Fin.append (fun _ : Fin r => (1 : ℝ)) b
    0 ≤ M_var_any a - Mk_val r ∧
      M_var_any a - Mk_val r ≤ (∑ i, qThresh (Mk_val r) (b i)) / ((r : ℝ) + 1) := by
  refine ⟨sub_nonneg.mpr (prefix_Mk_le hb), ?_⟩
  induction m with
  | zero =>
    have he : b = fun _ => 0 := funext fun i => i.elim0
    rw [he, M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones]
    simp
  | succ m ih =>
    let v := fun i : Fin m => b i.castSucc
    let t := b (Fin.last m)
    let a := Fin.append (fun _ : Fin r => (1 : ℝ)) v
    have hv : ∀ i, 0 ≤ v i := fun i => hb _
    have ha : ∀ i, 0 ≤ a i := by
      intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [a, hv]
    have he : Fin.snoc (α := fun _ => ℝ) v t = b := by
      ext j; refine Fin.lastCases ?_ ?_ j <;> simp [v, t]
    have hstep := threshold_interpolation_any ha (hb (Fin.last m)) (hu (Fin.last m))
      (M_var_any_nonneg a)
    have hq : qThresh (M_var_any a) t ≤ qThresh (Mk_val r) t := by
      unfold qThresh; split_ifs with h
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg (prefix_Mk_le hv))
          (sub_nonneg.mpr ((one_le_inv₀ h).mpr (hu _)))
      · exact le_rfl
    have hmax : max 0 (M_var_any (Fin.snoc a 1) - M_var_any a) ≤ 1 / ((r : ℝ) + 1) :=
      max_le (by positivity) (prefix_unit_step hv)
    have hcost : M_var_any (Fin.snoc a t) - M_var_any a ≤ qThresh (Mk_val r) t / ((r : ℝ) + 1) := by
      simp only [sub_self, max_self, mul_zero, zero_add] at hstep
      refine (le_max_right _ _).trans (hstep.trans ?_)
      rw [div_eq_mul_one_div]
      exact mul_le_mul hq hmax (le_max_left _ _) (qThresh_nonneg _ _)
    have hprev := ih (b := v) hv (fun i => hu _)
    have hrew : Fin.append (fun _ : Fin r => (1 : ℝ)) b = Fin.snoc a t := by
      unfold a; rw [← Fin.append_snoc, he]
    rw [hrew, Fin.sum_univ_castSucc, add_div]
    exact (sub_add_sub_cancel _ (M_var_any a) _).symm.le.trans
      ((add_le_add hcost hprev).trans_eq (add_comm _ _))

/-- Paper III, Theorem 1.4. Explicit bounds for the five half weights, including
a uniform inverse-square constant. -/
theorem five_halves_join_bounds {r : ℕ} (hr : 1 ≤ r) :
    let V := M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin 5 => (1/2 : ℝ)))
    0 ≤ V - Mk_val r ∧ V - Mk_val r ≤ 5 * exp (-Mk_val r) / ((r : ℝ) + 1) ∧
      5 * exp (-Mk_val r) / ((r : ℝ) + 1) ≤ 5 * exp 1 / ((r : ℝ) + 1) ^ 2 ∧
      V < Mk_val (r + 2) := by
  intro V
  have h := appended_weights_le (r := r) (b := fun _ : Fin 5 => (1/2 : ℝ))
    (by intros; norm_num) (by intros; norm_num)
  refine ⟨h.1, ?_, ?_, five_halves_join_strict_collapse r⟩
  · have hq : qThresh (Mk_val r) (1/2) = exp (-Mk_val r) := by norm_num [qThresh]
    simpa only [hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using h.2
  · have hlo : log ((r : ℝ) + 1) - 1 ≤ Mk_val r := by
      cases r with
      | zero => omega
      | succ k => simpa only [Nat.cast_succ, Mk_val] using Mk_ge_log_sub_one k
    have hex := Real.exp_le_exp.mpr (show -Mk_val r ≤ 1 - log ((r : ℝ) + 1) by linarith)
    rw [Real.exp_sub, Real.exp_log (by positivity)] at hex
    calc
      _ ≤ 5 * (exp 1 / ((r : ℝ) + 1)) / ((r : ℝ) + 1) := by gcongr
      _ = _ := by field_simp

end MaynardTaoAnalytic
