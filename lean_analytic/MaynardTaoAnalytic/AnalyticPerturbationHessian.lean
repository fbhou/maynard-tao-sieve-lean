module

public import MaynardTaoAnalytic.SmoothnessDecrease
public import MaynardTaoAnalytic.RealAnalyticity
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

/-!
# Real-Analytic Perturbation of `(M(u), Fhat u)`, Hellmann–Feynman Gradient,
# Exact Reduced-Resolvent Hessian Formula, and Exact Rank `k - 1`

Formalizes Paper I Theorem 1.2(c), Corollary 5.1 (derivative form), and Theorem 1.3(a) in
Lean 4 + Mathlib4:
1. Self-contained Catalan majorant bound `catSeq m ≤ 8^m` and real Lyapunov–Schmidt power-series
   perturbation of the top simple eigenvalue `M(u)` and normalized positive eigenfunction `Fhat u`
   around every `u₀ ∈ (0, ∞)^k` using the real reduced resolvent `S₀ = (M(u₀) I - A_{u₀}|_{H_⊥})⁻¹`.
2. Real analyticity `AnalyticOnNhd ℝ` of both `M_var` on `(0, ∞)^k` (`k ≥ 1`) and `Fhat` on
   `(0, ∞)^k` (`k ≥ 2`).
3. Exact Hellmann–Feynman Fréchet derivative and strictly positive coordinate partials
   `∂_{u_i} M(u) = J_i^{(k)}(Fhat u) > 0`, directly linked to Paper I Corollary 5.1.
4. Exact second-order reduced-resolvent Hessian formula
   `iteratedFDeriv ℝ 2 M_var u ![v, w] = 2 * ⟪Q_⊥ A_v g, S_u Q_⊥ A_w g⟫`,
   coercive lower bound `D_v^2 M(u) ≥ (2 / M(u)) * ‖Q_⊥ A_v g‖^2 ≥ 0`, exact kernel
   `ker ∇² M(u) = ℝ u`, and exact rank `rank ∇² M(u) = k - 1`.
-/

namespace MaynardTaoAnalytic

open MeasureTheory Set Filter Topology BigOperators
open scoped Classical NNReal ENNReal RealInnerProductSpace

/-! ## Section 1: Catalan Majorant Bound and Multilinear Combinators on `PiLp 1` -/

/-- Catalan numbers `C_0 = 1`, `C_{m+1} = ∑_{j=0}^m C_j C_{m-j}`. -/
def catSeq : ℕ → ℕ
  | 0 => 1
  | m + 1 => ∑ j : Fin (m + 1), catSeq j.1 * catSeq (m - j.1)

private lemma inv_sq_sum_le : ∀ m : ℕ,
    ∑ j : Fin (m + 1), (1 : ℝ) / (((j.1 : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((m : ℝ) + 1)
  | 0 => by norm_num
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    have ih := inv_sq_sum_le m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : 1 / (((m : ℝ) + 2) ^ 2) ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      have hdiff : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        field_simp [ne_of_gt hm1, ne_of_gt hm2]; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hm1 hm2) ?_
      nlinarith
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    have hcast : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
    rw [hcast]
    linarith

private lemma catSeq_sq_bound : ∀ m : ℕ, (((m : ℝ) + 1) ^ 2) * (catSeq m : ℝ) ≤ (8 : ℝ) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [catSeq]
    | succ m =>
      have hcat : (catSeq (m + 1) : ℝ) = ∑ j : Fin (m + 1), (catSeq j.1 : ℝ) * (catSeq (m - j.1) : ℝ) := by
        simp [catSeq]
      rw [hcat, Finset.mul_sum]
      have hterm : ∀ j : Fin (m + 1),
          (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * ((catSeq j.1 : ℝ) * (catSeq (m - j.1) : ℝ)) ≤
            (8 : ℝ) ^ m * (2 / (((j.1 : ℝ) + 1) ^ 2) + 2 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2)) := by
        intro j
        have hj_le : j.1 < m + 1 := j.2
        have hmj_le : m - j.1 < m + 1 := by omega
        have h1 := ih j.1 hj_le
        have h2 := ih (m - j.1) hmj_le
        have hj_pos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
        have hmj_pos : (0 : ℝ) < ((m - j.1 : ℕ) : ℝ) + 1 := by positivity
        have h1' : (catSeq j.1 : ℝ) ≤ (8 : ℝ) ^ j.1 / (((j.1 : ℝ) + 1) ^ 2) :=
          (le_div_iff₀ (sq_pos_of_pos hj_pos)).mpr (by linarith)
        have h2' : (catSeq (m - j.1) : ℝ) ≤ (8 : ℝ) ^ (m - j.1) / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2) :=
          (le_div_iff₀ (sq_pos_of_pos hmj_pos)).mpr (by linarith)
        have hpow : (8 : ℝ) ^ j.1 * (8 : ℝ) ^ (m - j.1) = (8 : ℝ) ^ m := by
          rw [← pow_add, show j.1 + (m - j.1) = m by omega]
        have hsum_idx : ((j.1 : ℝ) + 1) + (((m - j.1 : ℕ) : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) + 1 := by
          have hnat : j.1 + (m - j.1) = m := by omega
          have hreal : (j.1 : ℝ) + ((m - j.1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hnat
          push_cast; linarith
        have hpart : (((m + 1 : ℕ) : ℝ) + 1) / (((j.1 : ℝ) + 1) * (((m - j.1 : ℕ) : ℝ) + 1)) =
            1 / ((j.1 : ℝ) + 1) + 1 / (((m - j.1 : ℕ) : ℝ) + 1) := by
          rw [← hsum_idx]; field_simp [ne_of_gt hj_pos, ne_of_gt hmj_pos]; ring
        have hsq_le : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ((((j.1 : ℝ) + 1) ^ 2) * ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2)) ≤
            2 / (((j.1 : ℝ) + 1) ^ 2) + 2 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2) := by
          have hlhs : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / ((((j.1 : ℝ) + 1) ^ 2) * ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2)) =
              (1 / ((j.1 : ℝ) + 1) + 1 / (((m - j.1 : ℕ) : ℝ) + 1)) ^ 2 := by
            rw [← hpart, div_pow, mul_pow]
          rw [hlhs]
          have ha : (1 / ((j.1 : ℝ) + 1)) ^ 2 = 1 / (((j.1 : ℝ) + 1) ^ 2) := by rw [div_pow, one_pow]
          have hb : (1 / (((m - j.1 : ℕ) : ℝ) + 1)) ^ 2 = 1 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2) := by
            rw [div_pow, one_pow]
          rw [add_sq, ha, hb]
          have hdiff_nn : 0 ≤ (1 / ((j.1 : ℝ) + 1) - 1 / (((m - j.1 : ℕ) : ℝ) + 1)) ^ 2 := sq_nonneg _
          rw [sub_sq, ha, hb] at hdiff_nn
          have h2a : 2 / (((j.1 : ℝ) + 1) ^ 2) = 2 * (1 / (((j.1 : ℝ) + 1) ^ 2)) := by ring
          have h2b : 2 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2) = 2 * (1 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2)) := by ring
          linarith
        have hprod := mul_le_mul h1' h2' (Nat.cast_nonneg _)
          (div_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _))
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * ((catSeq j.1 : ℝ) * (catSeq (m - j.1) : ℝ))
            ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
                (((8 : ℝ) ^ j.1 / (((j.1 : ℝ) + 1) ^ 2)) *
                  ((8 : ℝ) ^ (m - j.1) / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2))) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
          _ = (8 : ℝ) ^ m * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 /
                ((((j.1 : ℝ) + 1) ^ 2) * ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2))) := by
              rw [← hpow]; field_simp [ne_of_gt hj_pos, ne_of_gt hmj_pos]
          _ ≤ (8 : ℝ) ^ m * (2 / (((j.1 : ℝ) + 1) ^ 2) + 2 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq_le (pow_nonneg (by norm_num) _)
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      conv_rhs at hsum_le => rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hrev : ∑ j : Fin (m + 1), (2 : ℝ) / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2) =
          ∑ j : Fin (m + 1), (2 : ℝ) / (((j.1 : ℝ) + 1) ^ 2) := by
        rw [← Equiv.sum_comp (Fin.revPerm (n := m + 1))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrev_val : m - (Fin.revPerm j).1 = j.1 := by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        rw [hrev_val]
      have hbd1 : ∑ j : Fin (m + 1), (2 : ℝ) / (((j.1 : ℝ) + 1) ^ 2) ≤ 4 := by
        have hrew : ∑ j : Fin (m + 1), (2 : ℝ) / (((j.1 : ℝ) + 1) ^ 2) =
            2 * ∑ j : Fin (m + 1), (1 : ℝ) / (((j.1 : ℝ) + 1) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        have h2 := inv_sq_sum_le m
        have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith
      calc ∑ j : Fin (m + 1), (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * ((catSeq j.1 : ℝ) * (catSeq (m - j.1) : ℝ))
          ≤ (8 : ℝ) ^ m * ((∑ j : Fin (m + 1), 2 / (((j.1 : ℝ) + 1) ^ 2)) +
              (∑ j : Fin (m + 1), 2 / ((((m - j.1 : ℕ) : ℝ) + 1) ^ 2))) := hsum_le
        _ ≤ (8 : ℝ) ^ m * 8 := by
            rw [hrev]
            exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _)
        _ = (8 : ℝ) ^ (m + 1) := by rw [pow_succ]

lemma catSeq_le_eight_pow (m : ℕ) : (catSeq m : ℝ) ≤ (8 : ℝ) ^ m := by
  have h1 := catSeq_sq_bound m
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hnn : (0 : ℝ) ≤ (catSeq m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Real `ℓ¹`-normed space `PiLp 1 (fun _ : Fin k => ℝ)`. -/
abbrev L1Vec (k : ℕ) := PiLp 1 (fun _ : Fin k => ℝ)

lemma l1NormR_eq {k : ℕ} (v : L1Vec k) : ‖v‖ = ∑ i : Fin k, |v i| := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

/-- Continuous `ℝ`-linear equivalence `(Fin k → ℝ) ≃L[ℝ] L1Vec k`. -/
noncomputable def l1EquivR (k : ℕ) : (Fin k → ℝ) ≃L[ℝ] L1Vec k :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin k => ℝ)).symm

/-- Prepend a bounded bilinear operator `B : E →ₗ[ℝ] F₁ →L[ℝ] F₂` onto an `m`-linear map `g`. -/
noncomputable def consMultilinear {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {m : ℕ} (B : E →ₗ[ℝ] F₁ →L[ℝ] F₂) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (g : E [×m]→L[ℝ] F₁) :
    E [×(m + 1)]→L[ℝ] F₂ :=
  let raw : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 1) => E) F₂ :=
    { toFun := fun v => B (v 0) (g (fun r => v r.succ))
      map_update_add' := fun v r x y => by
        refine Fin.cases ?_ ?_ r
        · have htail : ∀ z : E, (fun s : Fin m => Function.update v 0 z s.succ) = fun s => v s.succ :=
            fun z => funext fun s => Function.update_of_ne (Fin.succ_ne_zero s) z v
          simp only [Function.update_self, htail, map_add, add_apply]
        · intro r'
          have h0 : ∀ z : E, Function.update v r'.succ z 0 = v 0 :=
            fun z => Function.update_of_ne (Fin.succ_ne_zero r').symm z v
          have htail : ∀ z : E, (fun s : Fin m => Function.update v r'.succ z s.succ) =
              Function.update (fun s : Fin m => v s.succ) r' z := fun z => by
            funext s
            by_cases hs : s = r'
            · subst hs; simp
            · rw [Function.update_of_ne (fun h => hs (Fin.succ_injective _ h)),
                Function.update_of_ne hs]
          simp only [h0, htail, g.map_update_add, map_add]
      map_update_smul' := fun v r c x => by
        simp only [RingHom.id_apply]
        refine Fin.cases ?_ ?_ r
        · have htail : ∀ z : E, (fun s : Fin m => Function.update v 0 z s.succ) = fun s => v s.succ :=
            fun z => funext fun s => Function.update_of_ne (Fin.succ_ne_zero s) z v
          simp only [Function.update_self, htail, map_smul, smul_apply]
        · intro r'
          have h0 : ∀ z : E, Function.update v r'.succ z 0 = v 0 :=
            fun z => Function.update_of_ne (Fin.succ_ne_zero r').symm z v
          have htail : ∀ z : E, (fun s : Fin m => Function.update v r'.succ z s.succ) =
              Function.update (fun s : Fin m => v s.succ) r' z := fun z => by
            funext s
            by_cases hs : s = r'
            · subst hs; simp
            · rw [Function.update_of_ne (fun h => hs (Fin.succ_injective _ h)),
                Function.update_of_ne hs]
          simp only [h0, htail, g.map_update_smul, map_smul] }
  raw.mkContinuous (C * ‖g‖) fun v => by
    change ‖B (v 0) (g (fun r => v r.succ))‖ ≤ (C * ‖g‖) * ∏ r : Fin (m + 1), ‖v r‖
    rw [Fin.prod_univ_succ]
    calc ‖B (v 0) (g (fun r => v r.succ))‖
        ≤ C * ‖v 0‖ * ‖g (fun r => v r.succ)‖ := hB _ _
      _ ≤ C * ‖v 0‖ * (‖g‖ * ∏ r : Fin m, ‖v r.succ‖) :=
          mul_le_mul_of_nonneg_left (g.le_opNorm _) (mul_nonneg hC (norm_nonneg (v 0)))
      _ = (C * ‖g‖) * (‖v 0‖ * ∏ r : Fin m, ‖v r.succ‖) := by ring

lemma consMultilinear_apply {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {m : ℕ} (B : E →ₗ[ℝ] F₁ →L[ℝ] F₂) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (g : E [×m]→L[ℝ] F₁) (v : Fin (m + 1) → E) :
    consMultilinear B C hC hB g v = B (v 0) (g (fun r => v r.succ)) := rfl

lemma consMultilinear_norm_le {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {m : ℕ} (B : E →ₗ[ℝ] F₁ →L[ℝ] F₂) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (g : E [×m]→L[ℝ] F₁) :
    ‖consMultilinear B C hC hB g‖ ≤ C * ‖g‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC (norm_nonneg g)) fun v => by
    rw [consMultilinear_apply, Fin.prod_univ_succ]
    calc ‖B (v 0) (g (fun r => v r.succ))‖
        ≤ C * ‖v 0‖ * ‖g (fun r => v r.succ)‖ := hB _ _
      _ ≤ C * ‖v 0‖ * (‖g‖ * ∏ r : Fin m, ‖v r.succ‖) :=
          mul_le_mul_of_nonneg_left (g.le_opNorm _) (mul_nonneg hC (norm_nonneg (v 0)))
      _ = (C * ‖g‖) * (‖v 0‖ * ∏ r : Fin m, ‖v r.succ‖) := by ring

/-- Tensor-smul product of a scalar `a`-linear map `f` and a vector `b`-linear map `g` (`a + b = m`). -/
noncomputable def smulMultilinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b m : ℕ} (hab : a + b = m)
    (f : E [×a]→L[ℝ] ℝ) (g : E [×b]→L[ℝ] F) :
    E [×m]→L[ℝ] F :=
  let takeV : (Fin m → E) → (Fin a → E) := fun v r => v ⟨r.1, by omega⟩
  let dropV : (Fin m → E) → (Fin b → E) := fun v r => v ⟨a + r.1, by omega⟩
  let raw : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => E) F :=
    { toFun := fun v => f (takeV v) • g (dropV v)
      map_update_add' := fun v r x y => by
        by_cases hr : r.1 < a
        · have hdrop : ∀ z : E, dropV (Function.update v r z) = dropV v := fun z => by
            funext s; dsimp only [dropV]
            rw [Function.update_of_ne]
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have htake : ∀ z : E, takeV (Function.update v r z) =
              Function.update (takeV v) ⟨r.1, hr⟩ z := fun z => by
            funext s
            by_cases hs : s = ⟨r.1, hr⟩
            · subst hs
              simp only [takeV, Function.update_self]
            · have hne : (⟨s.1, by omega⟩ : Fin m) ≠ r := fun h =>
                hs (Fin.ext (by simpa using congrArg Fin.val h))
              simp only [takeV, Function.update_of_ne hne, Function.update_of_ne hs]
          simp only [hdrop, htake, f.map_update_add, add_smul]
        · have htake : ∀ z : E, takeV (Function.update v r z) = takeV v := fun z => by
            funext s; dsimp only [takeV]
            rw [Function.update_of_ne]
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hdrop : ∀ z : E, dropV (Function.update v r z) =
              Function.update (dropV v) ⟨r.1 - a, by omega⟩ z := fun z => by
            funext s
            by_cases hs : s = ⟨r.1 - a, by omega⟩
            · subst hs
              have heq : (⟨a + (r.1 - a), by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
              simp only [dropV, heq, Function.update_self]
            · have hne : (⟨a + s.1, by omega⟩ : Fin m) ≠ r := fun h => by
                have hv := congrArg Fin.val h; dsimp at hv
                exact hs (Fin.ext (by dsimp; omega))
              simp only [dropV, Function.update_of_ne hne, Function.update_of_ne hs]
          simp only [htake, hdrop, g.map_update_add, smul_add]
      map_update_smul' := fun v r c x => by
        simp only [RingHom.id_apply]
        by_cases hr : r.1 < a
        · have hdrop : ∀ z : E, dropV (Function.update v r z) = dropV v := fun z => by
            funext s; dsimp only [dropV]
            rw [Function.update_of_ne]
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have htake : ∀ z : E, takeV (Function.update v r z) =
              Function.update (takeV v) ⟨r.1, hr⟩ z := fun z => by
            funext s
            by_cases hs : s = ⟨r.1, hr⟩
            · subst hs
              simp only [takeV, Function.update_self]
            · have hne : (⟨s.1, by omega⟩ : Fin m) ≠ r := fun h =>
                hs (Fin.ext (by simpa using congrArg Fin.val h))
              simp only [takeV, Function.update_of_ne hne, Function.update_of_ne hs]
          simp only [hdrop, htake, f.map_update_smul, smul_eq_mul, mul_smul]
        · have htake : ∀ z : E, takeV (Function.update v r z) = takeV v := fun z => by
            funext s; dsimp only [takeV]
            rw [Function.update_of_ne]
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hdrop : ∀ z : E, dropV (Function.update v r z) =
              Function.update (dropV v) ⟨r.1 - a, by omega⟩ z := fun z => by
            funext s
            by_cases hs : s = ⟨r.1 - a, by omega⟩
            · subst hs
              have heq : (⟨a + (r.1 - a), by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
              simp only [dropV, heq, Function.update_self]
            · have hne : (⟨a + s.1, by omega⟩ : Fin m) ≠ r := fun h => by
                have hv := congrArg Fin.val h; dsimp at hv
                exact hs (Fin.ext (by dsimp; omega))
              simp only [dropV, Function.update_of_ne hne, Function.update_of_ne hs]
          simp only [htake, hdrop, g.map_update_smul]
          rw [smul_comm] }
  have hprod_split : ∀ v : Fin m → E,
      (∏ r : Fin a, ‖takeV v r‖) * (∏ r : Fin b, ‖dropV v r‖) = ∏ r : Fin m, ‖v r‖ := by
    intro v
    let eSplit : Fin a ⊕ Fin b ≃ Fin m :=
      { toFun := Sum.elim (fun r => ⟨r.1, by omega⟩) (fun r => ⟨a + r.1, by omega⟩)
        invFun := fun r => if h : r.1 < a then Sum.inl ⟨r.1, h⟩ else Sum.inr ⟨r.1 - a, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl r => simp [r.2]
          | inr r =>
            have hnot : ¬ (a + r.1 < a) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        right_inv := fun r => by
          dsimp only
          split_ifs with h
          · exact Fin.ext rfl
          · exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
    rfl
  raw.mkContinuous (‖f‖ * ‖g‖) fun v => by
    change ‖f (takeV v) • g (dropV v)‖ ≤ (‖f‖ * ‖g‖) * ∏ r : Fin m, ‖v r‖
    rw [norm_smul, ← hprod_split v]
    calc ‖f (takeV v)‖ * ‖g (dropV v)‖
        ≤ (‖f‖ * ∏ r : Fin a, ‖takeV v r‖) * (‖g‖ * ∏ r : Fin b, ‖dropV v r‖) :=
          mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg f) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = (‖f‖ * ‖g‖) * ((∏ r : Fin a, ‖takeV v r‖) * ∏ r : Fin b, ‖dropV v r‖) := by ring

lemma smulMultilinear_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b m : ℕ} (hab : a + b = m)
    (f : E [×a]→L[ℝ] ℝ) (g : E [×b]→L[ℝ] F) (v : Fin m → E) :
    smulMultilinear hab f g v =
      f (fun r => v ⟨r.1, by omega⟩) • g (fun r => v ⟨a + r.1, by omega⟩) := rfl

lemma smulMultilinear_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b m : ℕ} (hab : a + b = m)
    (f : E [×a]→L[ℝ] ℝ) (g : E [×b]→L[ℝ] F) :
    ‖smulMultilinear hab f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun v => ?_
  let eSplit : Fin a ⊕ Fin b ≃ Fin m :=
    { toFun := Sum.elim (fun r => ⟨r.1, by omega⟩) (fun r => ⟨a + r.1, by omega⟩)
      invFun := fun r => if h : r.1 < a then Sum.inl ⟨r.1, h⟩ else Sum.inr ⟨r.1 - a, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl r => simp [r.2]
        | inr r =>
          have hnot : ¬ (a + r.1 < a) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun r => by
        dsimp only
        split_ifs with h
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp; omega) }
  have hprod : (∏ r : Fin a, ‖v ⟨r.1, by omega⟩‖) * (∏ r : Fin b, ‖v ⟨a + r.1, by omega⟩‖) =
      ∏ r : Fin m, ‖v r‖ := by
    rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]; rfl
  rw [smulMultilinear_apply, norm_smul, ← hprod]
  calc ‖f (fun r => v ⟨r.1, by omega⟩)‖ * ‖g (fun r => v ⟨a + r.1, by omega⟩)‖
      ≤ (‖f‖ * ∏ r : Fin a, ‖v ⟨r.1, by omega⟩‖) * (‖g‖ * ∏ r : Fin b, ‖v ⟨a + r.1, by omega⟩‖) :=
        mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg f) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ = (‖f‖ * ‖g‖) * ((∏ r : Fin a, ‖v ⟨r.1, by omega⟩‖) * ∏ r : Fin b, ‖v ⟨a + r.1, by omega⟩‖) := by ring

/-! ## Section 2: Orthogonal Projection `Q_perp` and Real Reduced Resolvent `reducedResolvent` -/

instance instCompleteSpaceHPerp {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    CompleteSpace (H_perp hu) :=
  (Submodule.isClosed_orthogonal (Submodule.span ℝ {Fhat hu})).completeSpace_coe

/-- Orthogonal projection `Q_⊥ : L²(Δ_{n+2}) →L[ℝ] H_perp hu₀` onto `(ℝ Fhat hu₀)^⊥`. -/
noncomputable def Q_perp {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    L2Simplex (n + 2) →L[ℝ] H_perp hu :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨f - ⟪f, Fhat hu⟫ • Fhat hu, by
          rw [mem_H_perp_iff, inner_sub_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, (Fhat_spec hu).1, one_pow, mul_one, sub_self]⟩
      map_add' := fun f₁ f₂ => Subtype.ext (by
        simp only [inner_add_left, add_smul, Submodule.coe_add]; abel)
      map_smul' := fun c f => Subtype.ext (by
        simp only [real_inner_smul_left, mul_smul, RingHom.id_apply, SetLike.val_smul, smul_sub]) }
    1
    (fun f => by
      rw [one_mul]
      change ‖f - ⟪f, Fhat hu⟫ • Fhat hu‖ ≤ ‖f‖
      have hsq : ‖f - ⟪f, Fhat hu⟫ • Fhat hu‖ ^ 2 = ‖f‖ ^ 2 - ⟪f, Fhat hu⟫ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          (Fhat_spec hu).1, mul_one, sq_abs]
        ring
      nlinarith [norm_nonneg f, norm_nonneg (f - ⟪f, Fhat hu⟫ • Fhat hu), sq_nonneg ⟪f, Fhat hu⟫])

lemma Q_perp_coe {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (f : L2Simplex (n + 2)) :
    (Q_perp hu f).1 = f - ⟪f, Fhat hu⟫ • Fhat hu := rfl

lemma Q_perp_norm_le_one {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    ‖Q_perp hu‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma Q_perp_inner_right {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (f : L2Simplex (n + 2)) (y : H_perp hu) :
    ⟪(Q_perp hu f).1, y.1⟫ = ⟪f, y.1⟫ := by
  rw [Q_perp_coe, inner_sub_left, real_inner_smul_left, real_inner_comm y.1 (Fhat hu),
    (mem_H_perp_iff hu y.1).mp y.2, mul_zero, sub_zero]

lemma Q_perp_self_of_mem {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (y : H_perp hu) :
    Q_perp hu y.1 = y := by
  apply Subtype.ext
  rw [Q_perp_coe, (mem_H_perp_iff hu y.1).mp y.2, zero_smul, sub_zero]

/-- Real reduced resolvent `S_u := (M(u) I - A_u|_{H_⊥})⁻¹ : H_perp hu →L[ℝ] H_perp hu`. -/
noncomputable def reducedResolvent {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    H_perp hu →L[ℝ] H_perp hu :=
  neumannResolvent (A_u_perp hu) (M_var u) 1

lemma reducedResolvent_right_inv {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (y : H_perp hu) :
    M_var u • reducedResolvent hu y - A_u_perp hu (reducedResolvent hu y) = y := by
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  have h1 : ‖(A_u_perp hu) ^ 1‖ < (M_var u) ^ 1 := by
    rw [pow_one, pow_one]; exact lambda2_lt_M_var hu
  exact neumannResolvent_right_inv le_rfl hM_pos h1 y

lemma reducedResolvent_left_inv {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (y : H_perp hu) :
    reducedResolvent hu (M_var u • y - A_u_perp hu y) = y := by
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  have h1 : ‖(A_u_perp hu) ^ 1‖ < (M_var u) ^ 1 := by
    rw [pow_one, pow_one]; exact lambda2_lt_M_var hu
  exact neumannResolvent_left_inv le_rfl hM_pos h1 y

lemma reducedResolvent_opNorm_le {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    ‖reducedResolvent hu‖ ≤ (spectralGap hu)⁻¹ := by
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  have h1 := neumannResolvent_opNorm_le (T := A_u_perp hu) (lam := M_var u) (U := lambda2 hu)
    (R := lambda2 hu) (N := 1) hM_pos (norm_nonneg (A_u_perp hu)) le_rfl (by rw [pow_one]; exact le_rfl)
    (by rw [pow_one]; exact lambda2_lt_M_var hu)
  change ‖neumannResolvent (A_u_perp hu) (M_var u) 1‖ ≤ (M_var u - lambda2 hu)⁻¹
  simpa only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, pow_one,
    one_div] using h1

lemma reducedResolvent_symm {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (x y : H_perp hu) :
    ⟪(reducedResolvent hu x).1, y.1⟫ = ⟪x.1, (reducedResolvent hu y).1⟫ := by
  set a := reducedResolvent hu x
  set b := reducedResolvent hu y
  have hx : x.1 = M_var u • a.1 - A_u u a.1 := (congrArg Subtype.val (reducedResolvent_right_inv hu x)).symm
  have hy : y.1 = M_var u • b.1 - A_u u b.1 := (congrArg Subtype.val (reducedResolvent_right_inv hu y)).symm
  rw [hx, hy, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
  have hsym := A_u_isSymmetric u a.1 b.1
  change ⟪A_u u a.1, b.1⟫ = ⟪a.1, A_u u b.1⟫ at hsym
  rw [hsym]

/-- Exact coercivity of the reduced resolvent: `⟪y, S_u y⟫ ≥ (M(u))⁻¹ * ‖y‖^2` on `H_perp hu`. -/
lemma reducedResolvent_coercive {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (y : H_perp hu) :
    (M_var u)⁻¹ * ‖y.1‖ ^ 2 ≤ ⟪y.1, (reducedResolvent hu y).1⟫ := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  set a := reducedResolvent hu y
  have hy : y.1 = M_var u • a.1 - A_u u a.1 := (congrArg Subtype.val (reducedResolvent_right_inv hu y)).symm
  have hreid := symmetric_pos_norm_sq_le (A_u_isSymmetric u) (inner_A_u_nonneg hu_nn)
    (le_rfl : ‖A_u u‖ ≤ M_var u) a.1
  change ‖A_u u a.1‖ ^ 2 ≤ M_var u * ⟪a.1, A_u u a.1⟫ at hreid
  have hnorm_sq : ‖y.1‖ ^ 2 = (M_var u) ^ 2 * ‖a.1‖ ^ 2 - 2 * M_var u * ⟪a.1, A_u u a.1⟫ + ‖A_u u a.1‖ ^ 2 := by
    rw [hy, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt hM_pos),
      real_inner_smul_left]
    ring
  have hinner_eq : ⟪y.1, a.1⟫ = M_var u * ‖a.1‖ ^ 2 - ⟪a.1, A_u u a.1⟫ := by
    rw [hy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hsym := A_u_isSymmetric u a.1 a.1
    change ⟪A_u u a.1, a.1⟫ = ⟪a.1, A_u u a.1⟫ at hsym
    rw [hsym]
  have hkey : ‖y.1‖ ^ 2 ≤ M_var u * ⟪y.1, a.1⟫ := by nlinarith
  rw [inv_mul_eq_div, div_le_iff₀ hM_pos, mul_comm]
  exact hkey

/-! ## Section 3: Real Lyapunov–Schmidt / Catalan Power Series for `(M(u), Fhat u)` -/

/-- Bilinear perturbation operator `h ↦ A_u h : L1Vec (n + 2) →L[ℝ] (L2Simplex (n + 2) →L[ℝ] L2Simplex (n + 2))`. -/
noncomputable def A_pert (n : ℕ) :
    L1Vec (n + 2) →L[ℝ] (L2Simplex (n + 2) →L[ℝ] L2Simplex (n + 2)) :=
  LinearMap.mkContinuous
    { toFun := fun h => A_u (WithLp.ofLp h)
      map_add' := fun h₁ h₂ => by
        apply ContinuousLinearMap.ext; intro f
        simp only [A_u, FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          change (h₁ i + h₂ i) • A_op i f = h₁ i • A_op i f + h₂ i • A_op i f
          exact add_smul _ _ _
      map_smul' := fun c h => by
        apply ContinuousLinearMap.ext; intro f
        simp only [A_u, FunLike.coe_sum, Finset.sum_apply, smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          change (c * h i) • A_op i f = c • (h i • A_op i f)
          exact mul_smul _ _ _ }
    1
    (fun h => by
      rw [one_mul, l1NormR_eq]
      unfold A_u
      calc ‖∑ i : Fin (n + 2), h i • A_op i‖
          ≤ ∑ i : Fin (n + 2), ‖h i • A_op i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (n + 2), |h i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (A_op_norm_le_one i))

lemma A_pert_norm_le_one (n : ℕ) : ‖A_pert n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Bilinear map `(h, w) ↦ ⟪A_h w.1, g₀⟫` with bound `‖B_to_g0 h w‖ ≤ 1 * ‖h‖ * ‖w‖`. -/
noncomputable def B_to_g0 {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    L1Vec (n + 2) →ₗ[ℝ] (H_perp hu₀ →L[ℝ] ℝ) where
  toFun h := (innerSL ℝ (Fhat hu₀)).comp ((A_pert n h).comp (H_perp hu₀).subtypeL)
  map_add' h₁ h₂ := by
    apply ContinuousLinearMap.ext; intro w
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, map_add, add_apply]
  map_smul' c h := by
    apply ContinuousLinearMap.ext; intro w
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, map_smul, smul_apply, RingHom.id_apply]

lemma B_to_g0_bound {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    (h : L1Vec (n + 2)) (w : H_perp hu₀) :
    ‖B_to_g0 hu₀ h w‖ ≤ 1 * ‖h‖ * ‖w‖ := by
  change |⟪Fhat hu₀, A_pert n h w.1⟫| ≤ 1 * ‖h‖ * ‖w‖
  calc |⟪Fhat hu₀, A_pert n h w.1⟫|
      ≤ ‖Fhat hu₀‖ * ‖A_pert n h w.1‖ := abs_real_inner_le_norm _ _
    _ = ‖A_pert n h w.1‖ := by rw [(Fhat_spec hu₀).1, one_mul]
    _ ≤ ‖A_pert n h‖ * ‖w.1‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 * ‖h‖) * ‖w.1‖ := mul_le_mul_of_nonneg_right
        (le_trans (ContinuousLinearMap.le_opNorm (A_pert n) h)
          (mul_le_mul_of_nonneg_right (A_pert_norm_le_one n) (norm_nonneg h))) (norm_nonneg _)
    _ = 1 * ‖h‖ * ‖w‖ := rfl

/-- Bilinear map `(h, w) ↦ Q_⊥ (A_h w.1)` on `H_perp hu₀` with bound `‖B_perp h w‖ ≤ 1 * ‖h‖ * ‖w‖`. -/
noncomputable def B_perp {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    L1Vec (n + 2) →ₗ[ℝ] (H_perp hu₀ →L[ℝ] H_perp hu₀) where
  toFun h := (Q_perp hu₀).comp ((A_pert n h).comp (H_perp hu₀).subtypeL)
  map_add' h₁ h₂ := by
    apply ContinuousLinearMap.ext; intro w
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, map_add, add_apply]
  map_smul' c h := by
    apply ContinuousLinearMap.ext; intro w
    simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, map_smul, smul_apply, RingHom.id_apply]

lemma B_perp_bound {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    (h : L1Vec (n + 2)) (w : H_perp hu₀) :
    ‖B_perp hu₀ h w‖ ≤ 1 * ‖h‖ * ‖w‖ := by
  change ‖Q_perp hu₀ (A_pert n h w.1)‖ ≤ 1 * ‖h‖ * ‖w‖
  calc ‖Q_perp hu₀ (A_pert n h w.1)‖
      ≤ ‖Q_perp hu₀‖ * ‖A_pert n h w.1‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖A_pert n h‖ * ‖w.1‖) :=
        mul_le_mul (Q_perp_norm_le_one hu₀) (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((1 * ‖h‖) * ‖w.1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (le_trans (ContinuousLinearMap.le_opNorm (A_pert n) h)
            (mul_le_mul_of_nonneg_right (A_pert_norm_le_one n) (norm_nonneg h)))
          (norm_nonneg _)) zero_le_one
    _ = 1 * ‖h‖ * ‖w‖ := by rw [one_mul]; rfl

/-- Linear map `h ↦ ⟪g₀, A_h g₀⟫` (1st-order Hellmann–Feynman term) with norm `≤ 1`. -/
noncomputable def mu1CLM {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    L1Vec (n + 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫
      map_add' := fun h₁ h₂ => by simp [inner_add_right]
      map_smul' := fun c h => by simp [real_inner_smul_right] }
    1
    (fun h => by
      rw [one_mul, Real.norm_eq_abs]
      calc |⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫|
          ≤ ‖Fhat hu₀‖ * ‖A_pert n h (Fhat hu₀)‖ := abs_real_inner_le_norm _ _
        _ = ‖A_pert n h (Fhat hu₀)‖ := by rw [(Fhat_spec hu₀).1, one_mul]
        _ ≤ ‖A_pert n h‖ * ‖Fhat hu₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖A_pert n h‖ := by rw [(Fhat_spec hu₀).1, mul_one]
        _ ≤ ‖A_pert n‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (A_pert_norm_le_one n) (norm_nonneg h)
        _ = ‖h‖ := one_mul _)

lemma mu1CLM_norm_le_one {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ‖mu1CLM hu₀‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Linear map `h ↦ S₀ Q_⊥ A_h g₀` (1st-order eigenvector perturbation) with norm `≤ (spectralGap hu₀)⁻¹`. -/
noncomputable def w1CLM {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    L1Vec (n + 2) →L[ℝ] H_perp hu₀ :=
  LinearMap.mkContinuous
    { toFun := fun h => reducedResolvent hu₀ (Q_perp hu₀ (A_pert n h (Fhat hu₀)))
      map_add' := fun h₁ h₂ => by simp
      map_smul' := fun c h => by simp }
    (spectralGap hu₀)⁻¹
    (fun h => by
      have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
      calc ‖reducedResolvent hu₀ (Q_perp hu₀ (A_pert n h (Fhat hu₀)))‖
          ≤ ‖reducedResolvent hu₀‖ * ‖Q_perp hu₀ (A_pert n h (Fhat hu₀))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (spectralGap hu₀)⁻¹ * (1 * (1 * ‖h‖)) := by
            refine mul_le_mul (reducedResolvent_opNorm_le hu₀) ?_ (norm_nonneg _)
              (inv_nonneg.mpr (le_of_lt hgap_pos))
            calc ‖Q_perp hu₀ (A_pert n h (Fhat hu₀))‖
                ≤ ‖Q_perp hu₀‖ * ‖A_pert n h (Fhat hu₀)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (‖A_pert n h‖ * ‖Fhat hu₀‖) :=
                  mul_le_mul (Q_perp_norm_le_one hu₀) (ContinuousLinearMap.le_opNorm _ _)
                    (norm_nonneg _) zero_le_one
              _ = 1 * ‖A_pert n h‖ := by rw [(Fhat_spec hu₀).1, mul_one]
              _ ≤ 1 * (1 * ‖h‖) := mul_le_mul_of_nonneg_left
                  (le_trans (ContinuousLinearMap.le_opNorm (A_pert n) h)
                    (mul_le_mul_of_nonneg_right (A_pert_norm_le_one n) (norm_nonneg h))) zero_le_one
        _ = (spectralGap hu₀)⁻¹ * ‖h‖ := by ring)

lemma w1CLM_norm_le {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ‖w1CLM hu₀‖ ≤ (spectralGap hu₀)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (le_of_lt (spectralGap_pos hu₀).1)) _

/-- Mutual Catalan recursion defining the `m`-th multilinear terms `(μ_m, w_m)` of the real
Lyapunov–Schmidt perturbation series around `u₀`. -/
noncomputable def pertPair {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∀ m : ℕ, (L1Vec (n + 2) [×m]→L[ℝ] ℝ) × (L1Vec (n + 2) [×m]→L[ℝ] H_perp hu₀)
  | 0 => (0, 0)
  | 1 =>
    ((continuousMultilinearCurryFin1 ℝ (L1Vec (n + 2)) ℝ).symm (mu1CLM hu₀),
     (continuousMultilinearCurryFin1 ℝ (L1Vec (n + 2)) (H_perp hu₀)).symm (w1CLM hu₀))
  | m + 2 =>
    let prevW := (pertPair hu₀ (m + 1)).2
    let muNext := consMultilinear (B_to_g0 hu₀) 1 zero_le_one (B_to_g0_bound hu₀) prevW
    let term1 := consMultilinear (B_perp hu₀) 1 zero_le_one (B_perp_bound hu₀) prevW
    let term2 : L1Vec (n + 2) [×(m + 2)]→L[ℝ] H_perp hu₀ :=
      ∑ j : Fin (m + 1),
        smulMultilinear (a := j.1 + 1) (b := m + 1 - j.1) (m := m + 2) (by omega)
          (pertPair hu₀ (j.1 + 1)).1 (pertPair hu₀ (m + 1 - j.1)).2
    let wNext := (reducedResolvent hu₀).compContinuousMultilinearMap (term1 - term2)
    (muNext, wNext)
termination_by m => m
decreasing_by
  all_goals omega

/-- Formal real power series `μ(h) = ∑_{m ≥ 1} μ_m(h, ..., h)` for `M(u₀ + h) - M(u₀)`. -/
noncomputable def muSeries {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    FormalMultilinearSeries ℝ (L1Vec (n + 2)) ℝ :=
  fun m => (pertPair hu₀ m).1

/-- Formal real power series `w(h) = ∑_{m ≥ 1} w_m(h, ..., h)` for the `H_⊥`-perturbation of `Fhat`. -/
noncomputable def wSeries {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    FormalMultilinearSeries ℝ (L1Vec (n + 2)) (H_perp hu₀) :=
  fun m => (pertPair hu₀ m).2

@[simp] lemma muSeries_zero {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    muSeries hu₀ 0 = 0 := by
  unfold muSeries; rw [pertPair]

@[simp] lemma wSeries_zero {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    wSeries hu₀ 0 = 0 := by
  unfold wSeries; rw [pertPair]

@[simp] lemma muSeries_one {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    muSeries hu₀ 1 = (continuousMultilinearCurryFin1 ℝ (L1Vec (n + 2)) ℝ).symm (mu1CLM hu₀) := by
  unfold muSeries; rw [pertPair]

@[simp] lemma wSeries_one {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    wSeries hu₀ 1 = (continuousMultilinearCurryFin1 ℝ (L1Vec (n + 2)) (H_perp hu₀)).symm (w1CLM hu₀) := by
  unfold wSeries; rw [pertPair]

lemma muSeries_succ_succ {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (m : ℕ) :
    muSeries hu₀ (m + 2) =
      consMultilinear (B_to_g0 hu₀) 1 zero_le_one (B_to_g0_bound hu₀) (wSeries hu₀ (m + 1)) := by
  unfold muSeries wSeries; rw [pertPair]

lemma wSeries_succ_succ {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (m : ℕ) :
    wSeries hu₀ (m + 2) =
      (reducedResolvent hu₀).compContinuousMultilinearMap
        (consMultilinear (B_perp hu₀) 1 zero_le_one (B_perp_bound hu₀) (wSeries hu₀ (m + 1)) -
          ∑ j : Fin (m + 1),
            smulMultilinear (a := j.1 + 1) (b := m + 1 - j.1) (m := m + 2) (by omega)
              (muSeries hu₀ (j.1 + 1)) (wSeries hu₀ (m + 1 - j.1))) := by
  unfold muSeries wSeries; rw [pertPair]

private lemma norm_sum_cmm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → E [×k]→L[ℝ] F) : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ :=
  norm_sum_le s f

private lemma norm_sub_cmm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (a b : E [×k]→L[ℝ] F) :
    ‖a - b‖ ≤ ‖a‖ + ‖b‖ :=
  norm_sub_le a b

/-- Exact Catalan norm bounds: for all `m ≥ 1`,
`‖μ_m‖ ≤ K^(m-1) * catSeq (m - 1)` and `‖w_m‖ ≤ K^m * catSeq m` where `K = (spectralGap hu₀)⁻¹`. -/
lemma pertPair_norm_bound {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∀ m : ℕ, 1 ≤ m →
      ‖muSeries hu₀ m‖ ≤ (spectralGap hu₀)⁻¹ ^ (m - 1) * (catSeq (m - 1) : ℝ) ∧
      ‖wSeries hu₀ m‖ ≤ (spectralGap hu₀)⁻¹ ^ m * (catSeq m : ℝ) := by
  set K : ℝ := (spectralGap hu₀)⁻¹
  have hK_pos : 0 < K := inv_pos.mpr (spectralGap_pos hu₀).1
  have hK_nn : 0 ≤ K := le_of_lt hK_pos
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1
    match m with
    | 0 => omega
    | 1 =>
      have hcat1 : catSeq 1 = 1 := by simp [catSeq]
      rw [muSeries_one, wSeries_one, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        Nat.sub_self, pow_zero, pow_one, hcat1]
      simp only [catSeq, Nat.cast_one, mul_one]
      exact ⟨mu1CLM_norm_le_one hu₀, w1CLM_norm_le hu₀⟩
    | m + 2 =>
      have hprev := ih (m + 1) (by omega) (by omega)
      have hmu_bd : ‖muSeries hu₀ (m + 2)‖ ≤ K ^ (m + 1) * (catSeq (m + 1) : ℝ) := by
        rw [muSeries_succ_succ]
        calc ‖consMultilinear (B_to_g0 hu₀) 1 zero_le_one (B_to_g0_bound hu₀) (wSeries hu₀ (m + 1))‖
            ≤ 1 * ‖wSeries hu₀ (m + 1)‖ := consMultilinear_norm_le _ _ _ _ _
          _ ≤ 1 * (K ^ (m + 1) * (catSeq (m + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hprev.2 zero_le_one
          _ = K ^ (m + 1) * (catSeq (m + 1) : ℝ) := one_mul _
      have hw_bd : ‖wSeries hu₀ (m + 2)‖ ≤ K ^ (m + 2) * (catSeq (m + 2) : ℝ) := by
        let term1 : L1Vec (n + 2) [×(m + 2)]→L[ℝ] H_perp hu₀ :=
          consMultilinear (B_perp hu₀) 1 zero_le_one (B_perp_bound hu₀) (wSeries hu₀ (m + 1))
        let fterm : Fin (m + 1) → L1Vec (n + 2) [×(m + 2)]→L[ℝ] H_perp hu₀ :=
          fun j => smulMultilinear (a := j.1 + 1) (b := m + 1 - j.1) (m := m + 2) (by omega)
            (muSeries hu₀ (j.1 + 1)) (wSeries hu₀ (m + 1 - j.1))
        let term2 : L1Vec (n + 2) [×(m + 2)]→L[ℝ] H_perp hu₀ := ∑ j : Fin (m + 1), fterm j
        have ht1 : ‖term1‖ ≤ K ^ (m + 1) * (catSeq (m + 1) : ℝ) := by
          calc ‖term1‖ ≤ 1 * ‖wSeries hu₀ (m + 1)‖ := consMultilinear_norm_le _ _ _ _ _
            _ ≤ 1 * (K ^ (m + 1) * (catSeq (m + 1) : ℝ)) :=
                mul_le_mul_of_nonneg_left hprev.2 zero_le_one
            _ = K ^ (m + 1) * (catSeq (m + 1) : ℝ) := one_mul _
        have ht2 : ‖term2‖ ≤ ∑ j : Fin (m + 1),
            K ^ (m + 1) * ((catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ)) := by
          calc ‖term2‖
              ≤ ∑ j : Fin (m + 1), ‖fterm j‖ := norm_sum_cmm_le Finset.univ fterm
            _ ≤ ∑ j : Fin (m + 1),
                  K ^ (m + 1) * ((catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hja := (ih (j.1 + 1) (by omega) (by omega)).1
                have hjb := (ih (m + 1 - j.1) (by omega) (by omega)).2
                simp only [Nat.add_sub_cancel] at hja
                have hpow : K ^ j.1 * K ^ (m + 1 - j.1) = K ^ (m + 1) := by
                  rw [← pow_add, show j.1 + (m + 1 - j.1) = m + 1 by omega]
                calc ‖fterm j‖
                    ≤ ‖muSeries hu₀ (j.1 + 1)‖ * ‖wSeries hu₀ (m + 1 - j.1)‖ := smulMultilinear_norm_le _ _ _
                  _ ≤ (K ^ j.1 * (catSeq j.1 : ℝ)) * (K ^ (m + 1 - j.1) * (catSeq (m + 1 - j.1) : ℝ)) :=
                      mul_le_mul hja hjb (ContinuousMultilinearMap.opNorm_nonneg _)
                        (mul_nonneg (pow_nonneg hK_nn _) (Nat.cast_nonneg _))
                  _ = K ^ (m + 1) * ((catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ)) := by
                      rw [← hpow]; ring
        -- Combine `term1` (`r = m + 1` slot) and `term2` (`r = 0, ..., m` slots) to get `K^{m+1} * catSeq (m + 2)`!
        have hcat_sum : (catSeq (m + 1) : ℝ) + ∑ j : Fin (m + 1), (catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ) =
            (catSeq (m + 2) : ℝ) := by
          have hdef : (catSeq (m + 2) : ℝ) = ∑ j : Fin (m + 2), (catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ) := by
            simp [catSeq]
          conv_rhs => rw [hdef, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self]
          have hc0 : (catSeq 0 : ℝ) = 1 := by simp [catSeq]
          rw [hc0, mul_one, add_comm]
        have hdiff_bd : ‖term1 - term2‖ ≤ K ^ (m + 1) * (catSeq (m + 2) : ℝ) := by
          calc ‖term1 - term2‖ ≤ ‖term1‖ + ‖term2‖ := norm_sub_cmm_le term1 term2
            _ ≤ K ^ (m + 1) * (catSeq (m + 1) : ℝ) +
                ∑ j : Fin (m + 1), K ^ (m + 1) * ((catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ)) :=
                add_le_add ht1 ht2
            _ = K ^ (m + 1) * ((catSeq (m + 1) : ℝ) +
                ∑ j : Fin (m + 1), (catSeq j.1 : ℝ) * (catSeq (m + 1 - j.1) : ℝ)) := by
                rw [← Finset.mul_sum, ← mul_add]
            _ = K ^ (m + 1) * (catSeq (m + 2) : ℝ) := by rw [hcat_sum]
        rw [wSeries_succ_succ]
        calc ‖(reducedResolvent hu₀).compContinuousMultilinearMap (term1 - term2)‖
            ≤ ‖reducedResolvent hu₀‖ * ‖term1 - term2‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ K * (K ^ (m + 1) * (catSeq (m + 2) : ℝ)) :=
              mul_le_mul (reducedResolvent_opNorm_le hu₀) hdiff_bd
                (ContinuousMultilinearMap.opNorm_nonneg _) hK_nn
          _ = K ^ (m + 2) * (catSeq (m + 2) : ℝ) := by rw [pow_succ']; ring
      exact ⟨by rw [show m + 2 - 1 = m + 1 by omega]; exact hmu_bd, hw_bd⟩

lemma muSeries_radius_ge {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ENNReal.ofReal (spectralGap hu₀ / 8) ≤ (muSeries hu₀).radius := by
  set K : ℝ := (spectralGap hu₀)⁻¹
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  have hR_pos : 0 < spectralGap hu₀ / 8 := by positivity
  let Rnn : ℝ≥0 := ⟨spectralGap hu₀ / 8, le_of_lt hR_pos⟩
  have hRnn_eq : ENNReal.ofReal (spectralGap hu₀ / 8) = (Rnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hR_pos)]; rfl
  rw [hRnn_eq]
  refine FormalMultilinearSeries.le_radius_of_bound _ (spectralGap hu₀ / 8) fun m => ?_
  cases m with
  | zero =>
    simp [muSeries, pertPair, le_of_lt hR_pos]
  | succ m =>
    have hbd := (pertPair_norm_bound hu₀ (m + 1) (by omega)).1
    simp only [Nat.add_sub_cancel] at hbd
    have hcat := catSeq_le_eight_pow m
    have h8K : K * (spectralGap hu₀ / 8) = 1 / 8 := by
      unfold K; field_simp [ne_of_gt hgap_pos]
    calc ‖muSeries hu₀ (m + 1)‖ * (Rnn : ℝ) ^ (m + 1)
        ≤ (K ^ m * (8 : ℝ) ^ m) * (spectralGap hu₀ / 8) ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hR_pos) _)
          exact le_trans hbd (mul_le_mul_of_nonneg_left hcat (pow_nonneg (inv_nonneg.mpr (le_of_lt hgap_pos)) _))
      _ = ((K * (spectralGap hu₀ / 8)) * 8) ^ m * (spectralGap hu₀ / 8) := by
          rw [pow_succ, mul_pow, mul_pow]; ring
      _ = spectralGap hu₀ / 8 := by rw [h8K]; norm_num

lemma wSeries_radius_ge {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ENNReal.ofReal (spectralGap hu₀ / 8) ≤ (wSeries hu₀).radius := by
  set K : ℝ := (spectralGap hu₀)⁻¹
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  have hR_pos : 0 < spectralGap hu₀ / 8 := by positivity
  let Rnn : ℝ≥0 := ⟨spectralGap hu₀ / 8, le_of_lt hR_pos⟩
  have hRnn_eq : ENNReal.ofReal (spectralGap hu₀ / 8) = (Rnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hR_pos)]; rfl
  rw [hRnn_eq]
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun m => ?_
  cases m with
  | zero =>
    simp [wSeries, pertPair]
  | succ m =>
    have hbd := (pertPair_norm_bound hu₀ (m + 1) (by omega)).2
    have hcat := catSeq_le_eight_pow (m + 1)
    have h8K : K * (spectralGap hu₀ / 8) = 1 / 8 := by
      unfold K; field_simp [ne_of_gt hgap_pos]
    calc ‖wSeries hu₀ (m + 1)‖ * (Rnn : ℝ) ^ (m + 1)
        ≤ (K ^ (m + 1) * (8 : ℝ) ^ (m + 1)) * (spectralGap hu₀ / 8) ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hR_pos) _)
          exact le_trans hbd (mul_le_mul_of_nonneg_left hcat (pow_nonneg (inv_nonneg.mpr (le_of_lt hgap_pos)) _))
      _ = ((K * (spectralGap hu₀ / 8)) * 8) ^ (m + 1) := by
          rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [h8K]; norm_num

/-- Summability of the antidiagonal scalar-vector Cauchy product in any Banach space. -/
private lemma hilbert_summable_antidiagonal_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {a : ℕ → ℝ} {b : ℕ → H}
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2) := by
  have hscal := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => ‖a n‖) (g := fun n => ‖b n‖)
    (by simpa only [norm_norm] using ha) (by simpa only [norm_norm] using hb)
  refine (hscal.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_).of_norm
  calc ‖∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2‖
      ≤ ∑ kl ∈ Finset.antidiagonal n, ‖a kl.1 • b kl.2‖ := norm_sum_le _ _
    _ = ∑ kl ∈ Finset.antidiagonal n, ‖a kl.1‖ * ‖b kl.2‖ := by
        refine Finset.sum_congr rfl fun kl _ => norm_smul _ _
    _ ≤ ‖∑ kl ∈ Finset.antidiagonal n, ‖a kl.1‖ * ‖b kl.2‖‖ := by
        rw [Real.norm_eq_abs]; exact le_abs_self _

/-- Vector-valued Cauchy product via inner-product reduction to scalar `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`. -/
private lemma hilbert_tsum_smul_tsum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a : ℕ → ℝ} {b : ℕ → H}
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    (∑' n : ℕ, a n) • (∑' n : ℕ, b n) =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2 := by
  have hsum_anti : Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2) :=
    hilbert_summable_antidiagonal_smul ha hb
  -- Test against every `y : H` via `innerSL ℝ y`!
  have hinner : ∀ y : H, ⟪(∑' n : ℕ, a n) • (∑' n : ℕ, b n), y⟫ =
      ⟪∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2, y⟫ := by
    intro y
    have hby_norm : Summable (fun n => ‖⟪b n, y⟫‖) := by
      have h1 : Summable (fun n => ‖b n‖ * ‖y‖) := hb.mul_right ‖y‖
      refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (b n) y
    have hL : ⟪(∑' n : ℕ, a n) • (∑' n : ℕ, b n), y⟫ =
        (∑' n : ℕ, a n) * (∑' n : ℕ, ⟪b n, y⟫) := by
      rw [real_inner_smul_left]
      congr 1
      have h1 := ((innerSL ℝ y).hasSum hb.of_norm.hasSum).tsum_eq
      simpa only [innerSL_apply_apply, real_inner_comm] using h1.symm
    have hR : ⟪∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2, y⟫ =
        ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * ⟪b kl.2, y⟫ := by
      have h1 := ((innerSL ℝ y).hasSum hsum_anti.hasSum).tsum_eq
      simp only [innerSL_apply_apply] at h1
      rw [real_inner_comm, ← h1]
      congr 1; funext n
      simp only [inner_sum, real_inner_smul_right, real_inner_comm]
    rw [hL, hR]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hby_norm
  set X := (∑' n : ℕ, a n) • (∑' n : ℕ, b n)
  set Y := ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2
  have h0 : ‖X - Y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hinner (X - Y), sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- Shifted Cauchy product when `a 0 = 0` and `b 0 = 0`: the `n = 0, 1` antidiagonals vanish. -/
private lemma tsum_antidiagonal_shift_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a : ℕ → ℝ} {b : ℕ → H}
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    ∑' m : ℕ, ∑ kl ∈ Finset.antidiagonal (m + 2), a kl.1 • b kl.2 =
      (∑' n : ℕ, a n) • (∑' n : ℕ, b n) := by
  have hfull := hilbert_summable_antidiagonal_smul ha hb
  have hcauchy := hilbert_tsum_smul_tsum ha hb
  have h0 : ∑ kl ∈ Finset.antidiagonal 0, a kl.1 • b kl.2 = 0 := by simp [ha0]
  have h1 : ∑ kl ∈ Finset.antidiagonal 1, a kl.1 • b kl.2 = 0 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i • b j) 1]
    simp [Finset.sum_range_succ, ha0, hb0]
  rw [hcauchy, hfull.tsum_eq_zero_add, h0, zero_add]
  have hs2 := (hfull.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  have hs2' : ∑' k : ℕ, ∑ kl ∈ Finset.antidiagonal (k + 1), a kl.1 • b kl.2 =
      (∑ kl ∈ Finset.antidiagonal 1, a kl.1 • b kl.2) +
      ∑' k : ℕ, ∑ kl ∈ Finset.antidiagonal (k + 2), a kl.1 • b kl.2 := by
    simpa [add_assoc] using hs2
  rw [hs2', h1, zero_add]

private lemma tsum_shift_one_eq_of_zero {H : Type*} [NormedAddCommGroup H]
    {f : ℕ → H} (hf : Summable f) (h0 : f 0 = 0) :
    ∑' m : ℕ, f (m + 1) = ∑' m : ℕ, f m := by
  rw [hf.tsum_eq_zero_add, h0, zero_add]

private lemma tsum_split_two_eq {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {f : ℕ → H} (hf : Summable f) (h0 : f 0 = 0) :
    ∑' m : ℕ, f m = f 1 + ∑' m : ℕ, f (m + 2) := by
  rw [hf.tsum_eq_zero_add, h0, zero_add]
  have h2 := (hf.comp_injective (add_left_injective 1)).tsum_eq_zero_add
  simpa [add_assoc] using h2

private lemma eq_add_sub_of_group {E : Type*} [AddCommGroup E] (x y : E) :
    x = y + (x - y) := by abel

private lemma eigen_reassemble_alg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M μ c1 c2 : ℝ} {g w Aw Ahg Ahw qg qw : E}
    (hmu : μ = c1 + c2)
    (hw : M • w - Aw = qg + qw - μ • w)
    (h1 : Ahg = c1 • g + qg)
    (h2 : Ahw = c2 • g + qw) :
    M • g + Aw + Ahg + Ahw = (M + μ) • (g + w) := by
  have hq : qg + qw = M • w - Aw + μ • w := by rw [hw, sub_add_cancel]
  rw [h1, h2, add_smul, smul_add, smul_add]
  have hre : M • g + Aw + (c1 • g + qg) + (c2 • g + qw) =
      M • g + Aw + c1 • g + c2 • g + (qg + qw) := by abel
  rw [hre, hq, hmu, add_smul, add_smul]
  abel

/-- Norm-summability of the Catalan series `wSeries` and `muSeries` on `‖h‖ < spectralGap hu₀ / 8`. -/
private lemma pert_summable_norm {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {h : L1Vec (n + 2)} (hh : ‖h‖ < spectralGap hu₀ / 8) :
    Summable (fun m : ℕ => ‖wSeries hu₀ m (fun _ => h)‖) ∧
    Summable (fun m : ℕ => ‖muSeries hu₀ m (fun _ => h)‖) := by
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  have hr_lt : ‖h‖ * (8 * (spectralGap hu₀)⁻¹) < 1 := by
    have h1 := mul_lt_mul_of_pos_right hh (by positivity : (0 : ℝ) < 8 * (spectralGap hu₀)⁻¹)
    have h2 : spectralGap hu₀ / 8 * (8 * (spectralGap hu₀)⁻¹) = 1 := by
      field_simp [ne_of_gt hgap_pos]
    linarith
  have hgeom : Summable (fun m : ℕ => (‖h‖ * (8 * (spectralGap hu₀)⁻¹)) ^ m) :=
    summable_geometric_of_lt_one (by positivity) hr_lt
  constructor
  · refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    cases m with
    | zero => simp [wSeries_zero]
    | succ m =>
      have h1 := (wSeries hu₀ (m + 1)).le_opNorm (fun _ => h)
      have h2 := (pertPair_norm_bound hu₀ (m + 1) (by omega)).2
      have h3 := catSeq_le_eight_pow (m + 1)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      calc ‖wSeries hu₀ (m + 1) (fun _ => h)‖
          ≤ ((spectralGap hu₀)⁻¹ ^ (m + 1) * (8 : ℝ) ^ (m + 1)) * ‖h‖ ^ (m + 1) :=
            le_trans h1 (mul_le_mul_of_nonneg_right
              (le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg (inv_nonneg.mpr (le_of_lt hgap_pos)) _)))
              (pow_nonneg (norm_nonneg h) _))
        _ = (‖h‖ * (8 * (spectralGap hu₀)⁻¹)) ^ (m + 1) := by ring
  · refine (hgeom.mul_left (spectralGap hu₀ / 8)).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    cases m with
    | zero =>
      simp only [muSeries_zero, zero_apply, norm_zero, pow_zero, mul_one]
      positivity
    | succ m =>
      have h1 := (muSeries hu₀ (m + 1)).le_opNorm (fun _ => h)
      have h2 := (pertPair_norm_bound hu₀ (m + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at h2
      have h3 := catSeq_le_eight_pow m
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      calc ‖muSeries hu₀ (m + 1) (fun _ => h)‖
          ≤ ((spectralGap hu₀)⁻¹ ^ m * (8 : ℝ) ^ m) * ‖h‖ ^ (m + 1) :=
            le_trans h1 (mul_le_mul_of_nonneg_right
              (le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg (inv_nonneg.mpr (le_of_lt hgap_pos)) _)))
              (pow_nonneg (norm_nonneg h) _))
        _ = ‖h‖ * (‖h‖ * (8 * (spectralGap hu₀)⁻¹)) ^ m := by rw [pow_succ']; ring
        _ = spectralGap hu₀ / 8 * (‖h‖ * (8 * (spectralGap hu₀)⁻¹)) ^ (m + 1) := by
            rw [pow_succ']; field_simp [ne_of_gt hgap_pos]

/-- `g₀`-component identity of the Lyapunov–Schmidt perturbation series. -/
private lemma pert_mu_eq {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {h : L1Vec (n + 2)} (hh : ‖h‖ < spectralGap hu₀ / 8) :
    (muSeries hu₀).sum h =
      ⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫ + ⟪Fhat hu₀, A_pert n h ((wSeries hu₀).sum h).1⟫ := by
  obtain ⟨hsum_w_norm, hsum_mu_norm⟩ := pert_summable_norm hu₀ hh
  have hsum_w : Summable (fun m : ℕ => wSeries hu₀ m (fun _ => h)) := hsum_w_norm.of_norm
  have hsum_mu : Summable (fun m : ℕ => muSeries hu₀ m (fun _ => h)) := hsum_mu_norm.of_norm
  have hsplit : (muSeries hu₀).sum h = muSeries hu₀ 0 (fun _ => h) + muSeries hu₀ 1 (fun _ => h) +
      ∑' m : ℕ, muSeries hu₀ (m + 2) (fun _ => h) := by
    have h1 := hsum_mu.tsum_eq_zero_add
    have h2 := (hsum_mu.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    change ∑' m, muSeries hu₀ m (fun _ => h) = _
    rw [h1, show (∑' m, muSeries hu₀ (m + 1) (fun _ => h)) =
      muSeries hu₀ 1 (fun _ => h) + ∑' m, muSeries hu₀ (m + 2) (fun _ => h) from by
      simpa [add_assoc] using h2]
    ring
  have h0 : muSeries hu₀ 0 (fun _ => h) = 0 := by rw [muSeries_zero]; rfl
  have h1 : muSeries hu₀ 1 (fun _ => h) = ⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫ := by
    rw [muSeries_one]; rfl
  have htail : ∑' m : ℕ, muSeries hu₀ (m + 2) (fun _ => h) =
      ⟪Fhat hu₀, A_pert n h ((wSeries hu₀).sum h).1⟫ := by
    have hmap := ((B_to_g0 hu₀ h).hasSum hsum_w.hasSum).tsum_eq
    have hw_split : ∑' m : ℕ, B_to_g0 hu₀ h (wSeries hu₀ m (fun _ => h)) =
        ∑' m : ℕ, B_to_g0 hu₀ h (wSeries hu₀ (m + 1) (fun _ => h)) := by
      have hs := ((B_to_g0 hu₀ h).summable hsum_w).tsum_eq_zero_add
      have hz : B_to_g0 hu₀ h (wSeries hu₀ 0 (fun _ => h)) = 0 := by
        rw [wSeries_zero]; exact map_zero _
      rw [hs, hz, zero_add]
    have hstep : ∀ m : ℕ, muSeries hu₀ (m + 2) (fun _ => h) =
        B_to_g0 hu₀ h (wSeries hu₀ (m + 1) (fun _ => h)) := fun m => by
      rw [muSeries_succ_succ]; rfl
    simp_rw [hstep, ← hw_split]
    exact hmap
  rw [hsplit, h0, zero_add, h1, htail]

/-- `H_⊥`-component identity of the Lyapunov–Schmidt perturbation series. -/
private lemma pert_w_eq {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {h : L1Vec (n + 2)} (hh : ‖h‖ < spectralGap hu₀ / 8) :
    let w := (wSeries hu₀).sum h
    let μ := (muSeries hu₀).sum h
    M_var u₀ • w - A_u_perp hu₀ w =
      Q_perp hu₀ (A_pert n h (Fhat hu₀)) + B_perp hu₀ h w - μ • w := by
  intro w μ
  obtain ⟨hsum_w_norm, hsum_mu_norm⟩ := pert_summable_norm hu₀ hh
  have hsum_w : Summable (fun m : ℕ => wSeries hu₀ m (fun _ => h)) := hsum_w_norm.of_norm
  let T : H_perp hu₀ →L[ℝ] H_perp hu₀ := M_var u₀ • ContinuousLinearMap.id ℝ (H_perp hu₀) - A_u_perp hu₀
  have hTw : T w = M_var u₀ • w - A_u_perp hu₀ w := rfl
  rw [← hTw]
  have hT_tsum : T w = ∑' m : ℕ, T (wSeries hu₀ m (fun _ => h)) :=
    ((T.hasSum hsum_w.hasSum).tsum_eq).symm
  have hT0 : T (wSeries hu₀ 0 (fun _ => h)) = 0 := by
    rw [wSeries_zero]; exact map_zero T
  have hT_split : ∑' m : ℕ, T (wSeries hu₀ m (fun _ => h)) =
      T (wSeries hu₀ 1 (fun _ => h)) + ∑' m : ℕ, T (wSeries hu₀ (m + 2) (fun _ => h)) :=
    tsum_split_two_eq (H := H_perp hu₀) (T.summable hsum_w) hT0
  have hT1 : T (wSeries hu₀ 1 (fun _ => h)) = Q_perp hu₀ (A_pert n h (Fhat hu₀)) := by
    rw [wSeries_one]
    exact reducedResolvent_right_inv hu₀ (Q_perp hu₀ (A_pert n h (Fhat hu₀)))
  have hT_step : ∀ m : ℕ, T (wSeries hu₀ (m + 2) (fun _ => h)) =
      B_perp hu₀ h (wSeries hu₀ (m + 1) (fun _ => h)) -
        ∑ kl ∈ Finset.antidiagonal (m + 2),
          muSeries hu₀ kl.1 (fun _ => h) • wSeries hu₀ kl.2 (fun _ => h) := by
    intro m
    rw [wSeries_succ_succ]
    have hT_inv : ∀ y : H_perp hu₀, T (reducedResolvent hu₀ y) = y :=
      fun y => reducedResolvent_right_inv hu₀ y
    rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      hT_inv, sub_apply, consMultilinear_apply]
    congr 1
    have hanti : ∑ kl ∈ Finset.antidiagonal (m + 2),
          muSeries hu₀ kl.1 (fun _ => h) • wSeries hu₀ kl.2 (fun _ => h) =
        ∑ j : Fin (m + 1),
          muSeries hu₀ (j.1 + 1) (fun _ => h) • wSeries hu₀ (m + 1 - j.1) (fun _ => h) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => muSeries hu₀ a (fun _ => h) • wSeries hu₀ b (fun _ => h)) (m + 2)]
      rw [Finset.sum_range_succ, Nat.sub_self, wSeries_zero]
      simp only [zero_apply, smul_zero, add_zero]
      rw [Finset.sum_range_succ', muSeries_zero]
      simp only [zero_apply, zero_smul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range (fun j =>
        muSeries hu₀ (j + 1) (fun _ => h) • wSeries hu₀ (m + 2 - (j + 1)) (fun _ => h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : m + 2 - (j.1 + 1) = m + 1 - j.1 := by omega
      rw [hsub]
    rw [sum_apply, hanti]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smulMultilinear_apply]
  have hsum_B : Summable (fun m : ℕ => B_perp hu₀ h (wSeries hu₀ (m + 1) (fun _ => h))) :=
    ((B_perp hu₀ h).summable hsum_w).comp_injective (add_left_injective 1)
  have hfull_sum : Summable (fun k : ℕ =>
      ∑ kl ∈ Finset.antidiagonal k, muSeries hu₀ kl.1 (fun _ => h) • wSeries hu₀ kl.2 (fun _ => h)) :=
    hilbert_summable_antidiagonal_smul (H := H_perp hu₀)
      (a := fun m => muSeries hu₀ m (fun _ => h))
      (b := fun m => wSeries hu₀ m (fun _ => h)) hsum_mu_norm hsum_w_norm
  have hsum_anti : Summable (fun m : ℕ =>
      ∑ kl ∈ Finset.antidiagonal (m + 2),
        muSeries hu₀ kl.1 (fun _ => h) • wSeries hu₀ kl.2 (fun _ => h)) :=
    hfull_sum.comp_injective (add_left_injective 2)
  have hB_tsum : ∑' m : ℕ, B_perp hu₀ h (wSeries hu₀ (m + 1) (fun _ => h)) = B_perp hu₀ h w := by
    have hmap : ∑' m : ℕ, B_perp hu₀ h (wSeries hu₀ m (fun _ => h)) = B_perp hu₀ h w :=
      ((B_perp hu₀ h).hasSum hsum_w.hasSum).tsum_eq
    have hz : B_perp hu₀ h (wSeries hu₀ 0 (fun _ => h)) = 0 := by
      rw [wSeries_zero]; exact map_zero _
    rw [← hmap]
    exact tsum_shift_one_eq_of_zero (H := H_perp hu₀) ((B_perp hu₀ h).summable hsum_w) hz
  have hprod_tsum : ∑' m : ℕ, ∑ kl ∈ Finset.antidiagonal (m + 2),
        muSeries hu₀ kl.1 (fun _ => h) • wSeries hu₀ kl.2 (fun _ => h) = μ • w :=
    tsum_antidiagonal_shift_two (H := H_perp hu₀)
      (a := fun m => muSeries hu₀ m (fun _ => h))
      (b := fun m => wSeries hu₀ m (fun _ => h)) hsum_mu_norm hsum_w_norm
      (by rw [muSeries_zero]; rfl) (by rw [wSeries_zero]; rfl)
  rw [hT_tsum, hT_split, hT1]
  simp_rw [hT_step]
  rw [hsum_B.tsum_sub hsum_anti, hB_tsum, hprod_tsum, add_sub_assoc]

/-- Exact eigenvalue identity for the Catalan perturbation series on `‖h‖ < spectralGap hu₀ / 8`. -/
lemma pert_eigen_eq {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {h : L1Vec (n + 2)} (hh : ‖h‖ < spectralGap hu₀ / 8) :
    let w := (wSeries hu₀).sum h
    let μ := (muSeries hu₀).sum h
    A_u (u₀ + WithLp.ofLp h) (Fhat hu₀ + w.1) = (M_var u₀ + μ) • (Fhat hu₀ + w.1) := by
  dsimp only
  have hmu_eq := pert_mu_eq hu₀ hh
  have hw_eq := pert_w_eq hu₀ hh
  dsimp only at hw_eq
  revert hmu_eq hw_eq
  generalize (wSeries hu₀).sum h = w
  generalize (muSeries hu₀).sum h = μ
  intro hmu_eq hw_eq
  have hA_add : A_u (u₀ + WithLp.ofLp h) (Fhat hu₀ + w.1) =
      M_var u₀ • Fhat hu₀ + A_u u₀ w.1 + A_pert n h (Fhat hu₀) + A_pert n h w.1 := by
    have hadd_u : A_u (u₀ + WithLp.ofLp h) = A_u u₀ + A_pert n h := by
      apply ContinuousLinearMap.ext; intro f
      simp only [A_u, A_pert, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, add_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        change (u₀ i + h i) • A_op i f = u₀ i • A_op i f + h i • A_op i f
        exact add_smul _ _ _
    rw [hadd_u, add_apply, map_add, map_add, (Fhat_spec hu₀).2.2]
    exact (add_assoc _ _ _).symm
  have h1 : A_pert n h (Fhat hu₀) =
      ⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫ • Fhat hu₀ + (Q_perp hu₀ (A_pert n h (Fhat hu₀))).1 := by
    rw [Q_perp_coe, real_inner_comm]
    exact eq_add_sub_of_group (E := L2Simplex (n + 2)) _ _
  have h2 : A_pert n h w.1 =
      ⟪Fhat hu₀, A_pert n h w.1⟫ • Fhat hu₀ + (B_perp hu₀ h w).1 := by
    have hbp : (B_perp hu₀ h w).1 = (Q_perp hu₀ (A_pert n h w.1)).1 := by
      simp only [B_perp, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype]
    rw [hbp, Q_perp_coe, real_inner_comm]
    exact eq_add_sub_of_group (E := L2Simplex (n + 2)) _ _
  have hw_val := congrArg Subtype.val hw_eq
  simp only [Submodule.coe_sub, SetLike.val_smul, Submodule.coe_add] at hw_val
  have hAu : (A_u_perp hu₀ w).1 = A_u u₀ w.1 := rfl
  rw [hAu] at hw_val
  rw [hA_add]
  exact eigen_reassemble_alg (E := L2Simplex (n + 2)) hmu_eq hw_val h1 h2

/-- Norm bound `‖(wSeries hu₀).sum h‖ ≤ 8 * K * ‖h‖ / (1 - 8 * K * ‖h‖)` on `‖h‖ < γ(u₀)/8`. -/
lemma wSeries_sum_norm_le {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {h : L1Vec (n + 2)} (hh : ‖h‖ < spectralGap hu₀ / 8) :
    ‖(wSeries hu₀).sum h‖ ≤
      (‖h‖ * (8 * (spectralGap hu₀)⁻¹)) / (1 - ‖h‖ * (8 * (spectralGap hu₀)⁻¹)) := by
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  set r : ℝ := ‖h‖ * (8 * (spectralGap hu₀)⁻¹)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have h1 := mul_lt_mul_of_pos_right hh (by positivity : (0 : ℝ) < 8 * (spectralGap hu₀)⁻¹)
    have h2 : spectralGap hu₀ / 8 * (8 * (spectralGap hu₀)⁻¹) = 1 := by
      field_simp [ne_of_gt hgap_pos]
    linarith
  have hgeom : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr_nn hr_lt
  have hbd : ∀ m : ℕ, ‖wSeries hu₀ (m + 1) (fun _ => h)‖ ≤ r ^ (m + 1) := by
    intro m
    have h1 := (wSeries hu₀ (m + 1)).le_opNorm (fun _ => h)
    have h2 := (pertPair_norm_bound hu₀ (m + 1) (by omega)).2
    have h3 := catSeq_le_eight_pow (m + 1)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    calc ‖wSeries hu₀ (m + 1) (fun _ => h)‖
        ≤ ((spectralGap hu₀)⁻¹ ^ (m + 1) * (8 : ℝ) ^ (m + 1)) * ‖h‖ ^ (m + 1) :=
          le_trans h1 (mul_le_mul_of_nonneg_right
            (le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg (inv_nonneg.mpr (le_of_lt hgap_pos)) _)))
            (pow_nonneg (norm_nonneg h) _))
      _ = r ^ (m + 1) := by unfold r; ring
  have hsum_tail_geom : Summable (fun m : ℕ => r ^ (m + 1)) :=
    hgeom.comp_injective (add_left_injective 1)
  have hsum_w_norm : Summable (fun m : ℕ => ‖wSeries hu₀ m (fun _ => h)‖) := by
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    cases m with
    | zero => simp [wSeries, pertPair]
    | succ m => exact hbd m
  have hsplit : (wSeries hu₀).sum h = ∑' m : ℕ, wSeries hu₀ (m + 1) (fun _ => h) := by
    change ∑' m, wSeries hu₀ m (fun _ => h) = _
    rw [hsum_w_norm.of_norm.tsum_eq_zero_add]
    simp [wSeries, pertPair]
  rw [hsplit]
  calc ‖∑' m : ℕ, wSeries hu₀ (m + 1) (fun _ => h)‖
      ≤ ∑' m : ℕ, ‖wSeries hu₀ (m + 1) (fun _ => h)‖ :=
        norm_tsum_le_tsum_norm (hsum_w_norm.comp_injective (add_left_injective 1))
    _ ≤ ∑' m : ℕ, r ^ (m + 1) :=
        (hsum_w_norm.comp_injective (add_left_injective 1)).tsum_le_tsum hbd hsum_tail_geom
    _ = r * ∑' m : ℕ, r ^ m := by
        simp_rw [pow_succ']; exact tsum_mul_left
    _ = r / (1 - r) := by
        rw [tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]

/-- Exact identification on a neighborhood of `u₀`: `M_var (u₀ + h) = M_var u₀ + (muSeries hu₀).sum h`
and `Fhat hu' = (‖g₀ + w‖)⁻¹ • (g₀ + w)`. -/
lemma pert_eq_M_var_and_Fhat {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {h : L1Vec (n + 2)} (hh : ‖h‖ < spectralGap hu₀ / 24)
    (hu' : ∀ i, 0 < (u₀ + WithLp.ofLp h) i) :
    let w := (wSeries hu₀).sum h
    let μ := (muSeries hu₀).sum h
    M_var (u₀ + WithLp.ofLp h) = M_var u₀ + μ ∧
    Fhat hu' = (‖Fhat hu₀ + w.1‖)⁻¹ • (Fhat hu₀ + w.1) := by
  intro w μ
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  have hh8 : ‖h‖ < spectralGap hu₀ / 8 := by linarith
  have heig := pert_eigen_eq hu₀ hh8
  dsimp only at heig
  -- `‖w‖ ≤ 1/2` because `r = ‖h‖ * 8 / γ < 1/3`, so `r / (1 - r) < 1/2`!
  have hw_le : ‖w‖ ≤ 1 / 2 := by
    have h1 := wSeries_sum_norm_le hu₀ hh8
    set r : ℝ := ‖h‖ * (8 * (spectralGap hu₀)⁻¹)
    have hr_lt : r < 1 / 3 := by
      have hmul := mul_lt_mul_of_pos_right hh (by positivity : (0 : ℝ) < 8 * (spectralGap hu₀)⁻¹)
      have h2 : spectralGap hu₀ / 24 * (8 * (spectralGap hu₀)⁻¹) = 1 / 3 := by
        field_simp [ne_of_gt hgap_pos]; ring
      linarith
    have hden_pos : 0 < 1 - r := by linarith
    have hdiv : r / (1 - r) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos two_pos]; linarith
    exact le_trans h1 hdiv
  -- `v := Fhat hu₀ + w.1 ≠ 0` since `⟪v, Fhat hu₀⟫ = 1`
  have hv_inner : ⟪Fhat hu₀ + w.1, Fhat hu₀⟫ = 1 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, (Fhat_spec hu₀).1, one_pow,
      (mem_H_perp_iff hu₀ w.1).mp w.2, add_zero]
  have hv_ne : Fhat hu₀ + w.1 ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hv_inner; norm_num at hv_inner
  -- First show `M_var u₀ + μ ≤ M_var (u₀ + h)` (from eigenvalue equation + `v ≠ 0`)
  have hle : M_var u₀ + μ ≤ M_var (u₀ + WithLp.ofLp h) := by
    have h1 := ContinuousLinearMap.le_opNorm (A_u (u₀ + WithLp.ofLp h)) (Fhat hu₀ + w.1)
    rw [heig, norm_smul, Real.norm_eq_abs] at h1
    have hvn : 0 < ‖Fhat hu₀ + w.1‖ := norm_pos_iff.mpr hv_ne
    have habs : |M_var u₀ + μ| ≤ M_var (u₀ + WithLp.ofLp h) :=
      le_of_mul_le_mul_right h1 hvn
    exact le_trans (le_abs_self _) habs
  -- Exclude strict inequality `M_var u₀ + μ < M_var (u₀ + h)` via orthogonality to `Fhat hu'`!
  have hM_eq : M_var (u₀ + WithLp.ofLp h) = M_var u₀ + μ := by
    refine le_antisymm ?_ hle
    by_contra hlt; push Not at hlt
    -- Eigenvectors of symmetric `A_u (u₀ + h)` for distinct eigenvalues are orthogonal!
    have horth : ⟪Fhat hu', Fhat hu₀ + w.1⟫ = 0 := by
      have hsym := A_u_isSymmetric (u₀ + WithLp.ofLp h) (Fhat hu') (Fhat hu₀ + w.1)
      change ⟪A_u (u₀ + WithLp.ofLp h) (Fhat hu'), Fhat hu₀ + w.1⟫ =
          ⟪Fhat hu', A_u (u₀ + WithLp.ofLp h) (Fhat hu₀ + w.1)⟫ at hsym
      rw [(Fhat_spec hu').2.2, heig, real_inner_smul_left, real_inner_smul_right] at hsym
      have hne : M_var (u₀ + WithLp.ofLp h) - (M_var u₀ + μ) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have hprod : (M_var (u₀ + WithLp.ofLp h) - (M_var u₀ + μ)) * ⟪Fhat hu', Fhat hu₀ + w.1⟫ = 0 := by
        linarith
      exact (mul_eq_zero.mp hprod).resolve_left hne
    -- Hence `|⟪Fhat hu', Fhat hu₀⟫| = |⟪Fhat hu', w.1⟫| ≤ ‖w‖ ≤ 1/2`!
    have hc_bd : |⟪Fhat hu', Fhat hu₀⟫| ≤ 1 / 2 := by
      rw [inner_add_right] at horth
      have heq : ⟪Fhat hu', Fhat hu₀⟫ = -⟪Fhat hu', w.1⟫ := by linarith
      rw [heq, abs_neg]
      calc |⟪Fhat hu', w.1⟫| ≤ ‖Fhat hu'‖ * ‖w.1‖ := abs_real_inner_le_norm _ _
        _ = ‖w‖ := by rw [(Fhat_spec hu').1, one_mul]; rfl
        _ ≤ 1 / 2 := hw_le
    -- Upper bound `M_var (u₀ + h) = ⟪g', A_{u₀} g'⟫ + ⟪g', A_h g'⟫ ≤ λ₂ + γ * c^2 + ‖h‖`!
    set c : ℝ := ⟪Fhat hu', Fhat hu₀⟫
    set g_perp := Q_perp hu₀ (Fhat hu')
    have hpyth : ‖g_perp.1‖ ^ 2 = 1 - c ^ 2 := by
      rw [Q_perp_coe, norm_sub_sq_real, (Fhat_spec hu').1, one_pow, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, (Fhat_spec hu₀).1, mul_one, sq_abs]
      change 1 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
    have hA0_ub : ⟪Fhat hu', A_u u₀ (Fhat hu')⟫ ≤ M_var u₀ * c ^ 2 + lambda2 hu₀ * (1 - c ^ 2) := by
      have hg_split : Fhat hu' = c • Fhat hu₀ + g_perp.1 := by rw [Q_perp_coe]; abel
      have hA_split : A_u u₀ (Fhat hu') = (M_var u₀ * c) • Fhat hu₀ + (A_u_perp hu₀ g_perp).1 := by
        conv_lhs => rw [hg_split]
        rw [map_add, map_smul, (Fhat_spec hu₀).2.2, smul_smul, mul_comm]; rfl
      have h1 : ⟪Fhat hu', A_u u₀ (Fhat hu')⟫ =
          M_var u₀ * c ^ 2 + ⟪g_perp.1, (A_u_perp hu₀ g_perp).1⟫ := by
        conv_lhs => rw [hA_split, hg_split]
        rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, (Fhat_spec hu₀).1, one_pow, mul_one,
          real_inner_smul_left, real_inner_comm (A_u_perp hu₀ g_perp).1 (Fhat hu₀),
          (mem_H_perp_iff hu₀ _).mp (A_u_perp hu₀ g_perp).2, mul_zero,
          real_inner_smul_right, (mem_H_perp_iff hu₀ _).mp g_perp.2, mul_zero]
        ring
      have h2 : ⟪g_perp.1, (A_u_perp hu₀ g_perp).1⟫ ≤ lambda2 hu₀ * ‖g_perp.1‖ ^ 2 := by
        calc ⟪g_perp.1, (A_u_perp hu₀ g_perp).1⟫
            ≤ |⟪g_perp.1, (A_u_perp hu₀ g_perp).1⟫| := le_abs_self _
          _ ≤ ‖g_perp.1‖ * ‖(A_u_perp hu₀ g_perp).1‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖g_perp.1‖ * (lambda2 hu₀ * ‖g_perp.1‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (A_u_perp hu₀) g_perp) (norm_nonneg _)
          _ = lambda2 hu₀ * ‖g_perp.1‖ ^ 2 := by ring
      rw [h1, ← hpyth]; linarith
    have hAh_ub : ⟪Fhat hu', A_pert n h (Fhat hu')⟫ ≤ ‖h‖ := by
      calc ⟪Fhat hu', A_pert n h (Fhat hu')⟫
          ≤ |⟪Fhat hu', A_pert n h (Fhat hu')⟫| := le_abs_self _
        _ ≤ ‖Fhat hu'‖ * ‖A_pert n h (Fhat hu')‖ := abs_real_inner_le_norm _ _
        _ = ‖A_pert n h (Fhat hu')‖ := by rw [(Fhat_spec hu').1, one_mul]
        _ ≤ ‖A_pert n h‖ * ‖Fhat hu'‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖A_pert n h‖ := by rw [(Fhat_spec hu').1, mul_one]
        _ ≤ 1 * ‖h‖ := le_trans (ContinuousLinearMap.le_opNorm (A_pert n) h)
            (mul_le_mul_of_nonneg_right (A_pert_norm_le_one n) (norm_nonneg h))
        _ = ‖h‖ := one_mul _
    have hM'_eq : M_var (u₀ + WithLp.ofLp h) =
        ⟪Fhat hu', A_u u₀ (Fhat hu')⟫ + ⟪Fhat hu', A_pert n h (Fhat hu')⟫ := by
      have h1 : ⟪Fhat hu', A_u (u₀ + WithLp.ofLp h) (Fhat hu')⟫ = M_var (u₀ + WithLp.ofLp h) := by
        rw [(Fhat_spec hu').2.2, real_inner_smul_right, real_inner_self_eq_norm_sq,
          (Fhat_spec hu').1, one_pow, mul_one]
      have hadd_u : A_u (u₀ + WithLp.ofLp h) (Fhat hu') =
          A_u u₀ (Fhat hu') + A_pert n h (Fhat hu') := by
        simp only [A_u, A_pert, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          change (u₀ i + h i) • A_op i (Fhat hu') = u₀ i • A_op i (Fhat hu') + h i • A_op i (Fhat hu')
          exact add_smul _ _ _
      rw [← h1, hadd_u, inner_add_right]
    -- Lower bound `M_var (u₀ + h) ≥ M_var u₀ - ‖h‖`!
    have hM'_lb : M_var u₀ - ‖h‖ ≤ M_var (u₀ + WithLp.ofLp h) := by
      have h1 : ⟪Fhat hu₀, A_u (u₀ + WithLp.ofLp h) (Fhat hu₀)⟫ ≤ M_var (u₀ + WithLp.ofLp h) := by
        simpa only [(Fhat_spec hu₀).1, one_pow, mul_one] using
          inner_A_u_le_M_var (u₀ + WithLp.ofLp h) (Fhat hu₀)
      have hadd_u : A_u (u₀ + WithLp.ofLp h) (Fhat hu₀) =
          M_var u₀ • Fhat hu₀ + A_pert n h (Fhat hu₀) := by
        rw [← (Fhat_spec hu₀).2.2]
        simp only [A_u, A_pert, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          change (u₀ i + h i) • A_op i (Fhat hu₀) = u₀ i • A_op i (Fhat hu₀) + h i • A_op i (Fhat hu₀)
          exact add_smul _ _ _
      have hAh0 : -‖h‖ ≤ ⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫ := by
        have hab : |⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫| ≤ ‖h‖ := by
          calc |⟪Fhat hu₀, A_pert n h (Fhat hu₀)⟫|
              ≤ ‖Fhat hu₀‖ * ‖A_pert n h (Fhat hu₀)‖ := abs_real_inner_le_norm _ _
            _ = ‖A_pert n h (Fhat hu₀)‖ := by rw [(Fhat_spec hu₀).1, one_mul]
            _ ≤ ‖A_pert n h‖ * ‖Fhat hu₀‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖A_pert n h‖ := by rw [(Fhat_spec hu₀).1, mul_one]
            _ ≤ 1 * ‖h‖ := le_trans (ContinuousLinearMap.le_opNorm (A_pert n) h)
                (mul_le_mul_of_nonneg_right (A_pert_norm_le_one n) (norm_nonneg h))
            _ = ‖h‖ := one_mul _
        exact neg_le_of_abs_le hab
      rw [hadd_u, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        (Fhat_spec hu₀).1, one_pow, mul_one] at h1
      linarith
    have hc2 : c ^ 2 ≤ 1 / 4 := by
      have : |c| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hc_bd)
      rw [sq_abs] at this; linarith
    have hgap_def : M_var u₀ - lambda2 hu₀ = spectralGap hu₀ := rfl
    nlinarith
  -- Deduce `Fhat hu' = ‖Fhat hu₀ + w.1‖⁻¹ • (Fhat hu₀ + w.1)` by `maximizer_unique` + positivity!
  refine ⟨hM_eq, ?_⟩
  have hF'_ne : Fhat hu' ≠ 0 := by
    intro h0; have := (Fhat_spec hu').1; rw [h0, norm_zero] at this; norm_num at this
  rw [← hM_eq] at heig
  obtain ⟨c, hc_eq⟩ := maximizer_unique hu' hF'_ne heig (Fhat_spec hu').2.2
  -- Show `c > 0` using `⟪Fhat hu', Fhat hu₀⟫ ≥ 0` and `c * ⟪Fhat hu', Fhat hu₀⟫ = 1`!
  have hinner_nn : 0 ≤ ⟪Fhat hu', Fhat hu₀⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [(Fhat_spec hu').2.1, (Fhat_spec hu₀).2.1] with x hx1 hx2
    exact mul_nonneg hx2 hx1
  have hprod1 : c * ⟪Fhat hu', Fhat hu₀⟫ = 1 := by
    rw [hc_eq, real_inner_smul_left] at hv_inner
    exact hv_inner
  have hc_pos : 0 < c := by nlinarith
  have hnorm_v : ‖Fhat hu₀ + w.1‖ = c := by
    rw [hc_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), (Fhat_spec hu').1, mul_one]
  rw [hnorm_v, hc_eq, inv_smul_smul₀ (ne_of_gt hc_pos)]

/-! ## Section 4: Real Analyticity of `M_var` and `Fhat`, Hellmann–Feynman, and Corollary 5.1 -/

/-- Explicit shifted power series for `M_var` around `u₀ ∈ (0, ∞)^{n+2}` on `(Fin (n + 2) → ℝ)`. -/
noncomputable def M_var_powerSeries {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    FormalMultilinearSeries ℝ (Fin (n + 2) → ℝ) ℝ :=
  (constFormalMultilinearSeries ℝ (L1Vec (n + 2)) (M_var u₀) + muSeries hu₀).compContinuousLinearMap
    (l1EquivR (n + 2)).toContinuousLinearMap

/-- `M_var` admits the explicit power series `M_var_powerSeries hu₀` on an open ball around `u₀`. -/
theorem M_var_hasFPowerSeriesAt {n : ℕ} {u₀ : Fin (n + 2) → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    HasFPowerSeriesAt M_var (M_var_powerSeries hu₀) u₀ := by
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  -- Radius `r₀ > 0` such that `‖h‖_∞ < r₀` implies `‖l1EquivR h‖ < γ(u₀)/24` and `∀ i, 0 < u₀ i + h i`
  let m_u0 : ℝ := Finset.univ.inf' Finset.univ_nonempty u₀
  have hm_pos : 0 < m_u0 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hu₀ i
  set r₀ : ℝ := min (m_u0 / 2) (spectralGap hu₀ / (24 * ((n + 2 : ℕ) : ℝ)))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hm_pos) (div_pos hgap_pos (by positivity))
  -- First build `HasFPowerSeriesOnBall` for `fun y => M_var u₀ + (muSeries hu₀).sum y` at `0` on `L1Vec (n + 2)`!
  have hR_pos : 0 < spectralGap hu₀ / 8 := by positivity
  have hps_mu : HasFPowerSeriesOnBall (fun y : L1Vec (n + 2) => (muSeries hu₀).sum y)
      (muSeries hu₀) 0 (ENNReal.ofReal (spectralGap hu₀ / 8)) :=
    ((muSeries hu₀).hasFPowerSeriesOnBall
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR_pos) (muSeries_radius_ge hu₀))).mono
      (ENNReal.ofReal_pos.mpr hR_pos) (muSeries_radius_ge hu₀)
  have hps_sum : HasFPowerSeriesOnBall (fun y : L1Vec (n + 2) => M_var u₀ + (muSeries hu₀).sum y)
      (constFormalMultilinearSeries ℝ (L1Vec (n + 2)) (M_var u₀) + muSeries hu₀) 0
      (ENNReal.ofReal (spectralGap hu₀ / 8)) :=
    (hasFPowerSeriesOnBall_const.mono (ENNReal.ofReal_pos.mpr hR_pos) le_top).add hps_mu
  -- Pull back along `l1EquivR (n + 2)` to `Fin (n + 2) → ℝ` at `0`, then shift to `u₀`!
  have hps_pull : HasFPowerSeriesAt
      (fun v : Fin (n + 2) → ℝ => M_var u₀ + (muSeries hu₀).sum (l1EquivR (n + 2) v))
      (M_var_powerSeries hu₀) 0 := by
    have hcomp := hps_sum.compContinuousLinearMap (u := (l1EquivR (n + 2)).toContinuousLinearMap)
    exact hcomp.hasFPowerSeriesAt
  have hps_shift : HasFPowerSeriesAt
      (fun u : Fin (n + 2) → ℝ => M_var u₀ + (muSeries hu₀).sum (l1EquivR (n + 2) (u - u₀)))
      (M_var_powerSeries hu₀) u₀ := by
    simpa only [zero_add] using hps_pull.comp_sub u₀
  refine hps_shift.congr ?_
  filter_upwards [Metric.ball_mem_nhds u₀ hr₀_pos] with u hu_ball
  rw [Metric.mem_ball, dist_eq_norm] at hu_ball
  have hcoord : ∀ i : Fin (n + 2), |u i - u₀ i| < r₀ := fun i =>
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - u₀) i) hu_ball
  have hl1 : ‖l1EquivR (n + 2) (u - u₀)‖ < spectralGap hu₀ / 24 := by
    rw [l1NormR_eq]
    have hlt_each : ∀ i : Fin (n + 2), |(l1EquivR (n + 2) (u - u₀)) i| < r₀ := fun i => hcoord i
    calc ∑ i : Fin (n + 2), |(l1EquivR (n + 2) (u - u₀)) i|
        < ∑ _i : Fin (n + 2), r₀ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt_each i
      _ = ((n + 2 : ℕ) : ℝ) * r₀ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 2 : ℕ) : ℝ) * (spectralGap hu₀ / (24 * ((n + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = spectralGap hu₀ / 24 := by
          have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have hu_pos : ∀ i : Fin (n + 2), 0 < (u₀ + WithLp.ofLp (l1EquivR (n + 2) (u - u₀))) i := by
    intro i
    have heq : (u₀ + WithLp.ofLp (l1EquivR (n + 2) (u - u₀))) i = u i := by
      simp [l1EquivR]
    rw [heq]
    have h1 := (abs_lt.mp (hcoord i)).1
    have h2 : m_u0 ≤ u₀ i := Finset.inf'_le u₀ (Finset.mem_univ i)
    have h3 : r₀ ≤ m_u0 / 2 := min_le_left _ _
    linarith
  have hsum_eq := (pert_eq_M_var_and_Fhat hu₀ hl1 hu_pos).1
  have hu_rew : u₀ + WithLp.ofLp (l1EquivR (n + 2) (u - u₀)) = u := by
    ext i; simp [l1EquivR]
  rw [hu_rew] at hsum_eq
  exact hsum_eq.symm

/-- **Paper I Theorem 1.2(c) (Real Analyticity of `M_var` on `(0, ∞)^k`):**
For every dimension `k = n + 1 ≥ 1`, `M_var` is real-analytic (`AnalyticOnNhd ℝ`) on the open
positive orthant `{u : Fin (n + 1) → ℝ | ∀ i, 0 < u i}`. -/
theorem M_var_real_analytic {n : ℕ} :
    AnalyticOnNhd ℝ (M_var (n := n)) {u : Fin (n + 1) → ℝ | ∀ i, 0 < u i} := by
  cases n with
  | zero =>
    intro u₀ hu₀
    have hopen : IsOpen {u : Fin 1 → ℝ | ∀ i, 0 < u i} := by
      have : {u : Fin 1 → ℝ | ∀ i, 0 < u i} = (fun u : Fin 1 → ℝ => u 0) ⁻¹' Set.Ioi 0 := by
        ext u; constructor
        · intro h; exact h 0
        · intro h i; fin_cases i; exact h
      rw [this]
      exact isOpen_Ioi.preimage (continuous_apply 0)
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt u₀).congr ?_
    filter_upwards [hopen.mem_nhds hu₀] with u hu
    exact ((M_var_dim1 (le_of_lt (hu 0))).1).symm
  | succ n =>
    intro u₀ hu₀
    exact (M_var_hasFPowerSeriesAt hu₀).analyticAt

/-- **Paper I Theorem 1.2(c) (Real Analyticity of `Fhat` on `(0, ∞)^k`):**
For every dimension `k = n + 2 ≥ 2`, the canonical normalized positive maximizer map
`u ↦ Fhat hu` is real-analytic (`AnalyticOnNhd ℝ`) into `L²(Δ_{n+2})` on `{u | ∀ i, 0 < u i}`. -/
theorem Fhat_real_analytic {n : ℕ} :
    AnalyticOnNhd ℝ
      (fun u : Fin (n + 2) → ℝ => if hu : ∀ i, 0 < u i then Fhat hu else 0)
      {u : Fin (n + 2) → ℝ | ∀ i, 0 < u i} := by
  intro u₀ hu₀
  have hgap_pos : 0 < spectralGap hu₀ := (spectralGap_pos hu₀).1
  let m_u0 : ℝ := Finset.univ.inf' Finset.univ_nonempty u₀
  have hm_pos : 0 < m_u0 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hu₀ i
  set r₀ : ℝ := min (m_u0 / 2) (spectralGap hu₀ / (24 * ((n + 2 : ℕ) : ℝ)))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hm_pos) (div_pos hgap_pos (by positivity))
  -- Analyticity of `u ↦ w(u - u₀) : (Fin (n + 2) → ℝ) → L2Simplex (n + 2)` at `u₀`
  have hR_pos : 0 < spectralGap hu₀ / 8 := by positivity
  have hw_an0 : AnalyticAt ℝ (fun y : L1Vec (n + 2) => (wSeries hu₀).sum y) 0 :=
    (((wSeries hu₀).hasFPowerSeriesOnBall
      (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR_pos) (wSeries_radius_ge hu₀))).mono
      (ENNReal.ofReal_pos.mpr hR_pos) (wSeries_radius_ge hu₀)).analyticAt
  let wMap : (Fin (n + 2) → ℝ) → L2Simplex (n + 2) :=
    fun u => ((wSeries hu₀).sum (l1EquivR (n + 2) (u - u₀))).1
  have hwMap_an : AnalyticAt ℝ wMap u₀ := by
    have hshift : AnalyticAt ℝ (fun u : Fin (n + 2) → ℝ => l1EquivR (n + 2) (u - u₀)) u₀ :=
      ((l1EquivR (n + 2)).toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have h0 : l1EquivR (n + 2) (u₀ - u₀) = 0 := by simp
    have hw_comp : AnalyticAt ℝ (fun u => (wSeries hu₀).sum (l1EquivR (n + 2) (u - u₀))) u₀ :=
      hw_an0.comp_of_eq hshift h0
    exact ((H_perp hu₀).subtypeL.analyticAt _).comp hw_comp
  -- Analyticity of `u ↦ ⟪wMap u, wMap u⟫` at `u₀` (vanishing at `u₀`!)
  let sqNormW : (Fin (n + 2) → ℝ) → ℝ := fun u => ⟪wMap u, wMap u⟫
  have hsq_an : AnalyticAt ℝ sqNormW u₀ := by
    have hbil := (innerSL ℝ (E := L2Simplex (n + 2))).analyticAt_bilinear (wMap u₀, wMap u₀)
    have hpair : AnalyticAt ℝ (fun u => (wMap u, wMap u)) u₀ := hwMap_an.prod hwMap_an
    exact hbil.comp_of_eq hpair rfl
  have hsq_zero : sqNormW u₀ = 0 := by
    have hw0 : wMap u₀ = 0 := by
      simp only [wMap, sub_self, map_zero]
      have h0 : (wSeries hu₀).sum 0 = 0 := by
        change ∑' m, wSeries hu₀ m (fun _ => 0) = 0
        have hall : (fun m : ℕ => wSeries hu₀ m (fun _ => 0)) = fun _ => 0 := by
          funext m
          cases m with
          | zero => simp [wSeries_zero]
          | succ m => exact (wSeries hu₀ (m + 1)).map_coord_zero (0 : Fin (m + 1)) rfl
        rw [hall, tsum_zero]
      rw [h0]; rfl
    simp [sqNormW, hw0]
  -- Analyticity of `u ↦ (1 + sqNormW u) ^ (-(1/2 : ℝ))` at `u₀` via `Real.one_add_rpow_hasFPowerSeriesAt_zero`!
  have hpow_an : AnalyticAt ℝ (fun u => (1 + sqNormW u) ^ (-(1 / 2 : ℝ))) u₀ := by
    have hrpow : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ (-(1 / 2 : ℝ))) 0 :=
      (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := -(1 / 2 : ℝ))).analyticAt
    exact hrpow.comp_of_eq hsq_an hsq_zero
  have hv_an : AnalyticAt ℝ (fun u => Fhat hu₀ + wMap u) u₀ := analyticAt_const.add hwMap_an
  have hnorm_an : AnalyticAt ℝ (fun u => ((1 + sqNormW u) ^ (-(1 / 2 : ℝ))) • (Fhat hu₀ + wMap u)) u₀ :=
    hpow_an.smul hv_an
  refine hnorm_an.congr ?_
  filter_upwards [Metric.ball_mem_nhds u₀ hr₀_pos] with u hu_ball
  rw [Metric.mem_ball, dist_eq_norm] at hu_ball
  have hcoord : ∀ i : Fin (n + 2), |u i - u₀ i| < r₀ := fun i =>
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - u₀) i) hu_ball
  have hl1 : ‖l1EquivR (n + 2) (u - u₀)‖ < spectralGap hu₀ / 24 := by
    rw [l1NormR_eq]
    calc ∑ i : Fin (n + 2), |(l1EquivR (n + 2) (u - u₀)) i|
        < ∑ _i : Fin (n + 2), r₀ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcoord i
      _ = ((n + 2 : ℕ) : ℝ) * r₀ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 2 : ℕ) : ℝ) * (spectralGap hu₀ / (24 * ((n + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = spectralGap hu₀ / 24 := by
          have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have hu_pos : ∀ i : Fin (n + 2), 0 < u i := by
    intro i
    have h1 := (abs_lt.mp (hcoord i)).1
    have h2 : m_u0 ≤ u₀ i := Finset.inf'_le u₀ (Finset.mem_univ i)
    have h3 : r₀ ≤ m_u0 / 2 := min_le_left _ _
    linarith
  have hu_rew : u₀ + WithLp.ofLp (l1EquivR (n + 2) (u - u₀)) = u := by
    ext i; simp [l1EquivR]
  have hu'_pos : ∀ i, 0 < (u₀ + WithLp.ofLp (l1EquivR (n + 2) (u - u₀))) i := by
    rwa [hu_rew]
  have hF_eq := (pert_eq_M_var_and_Fhat hu₀ hl1 hu'_pos).2
  have hF_eq' : Fhat hu_pos = (‖Fhat hu₀ + wMap u‖)⁻¹ • (Fhat hu₀ + wMap u) := by
    have heq_fhat : Fhat hu_pos = Fhat hu'_pos := by congr 1; exact hu_rew.symm
    rw [heq_fhat]; exact hF_eq
  rw [dite_eq_left_of_eq_true (eq_true hu_pos), hF_eq']
  congr 1
  -- Show `(1 + sqNormW u) ^ (-(1/2)) = (‖Fhat hu₀ + wMap u‖)⁻¹` via Pythagoras!
  have hpyth : ‖Fhat hu₀ + wMap u‖ ^ 2 = 1 + sqNormW u := by
    rw [norm_add_sq_real, (Fhat_spec hu₀).1, one_pow,
      real_inner_comm (wMap u) (Fhat hu₀),
      (mem_H_perp_iff hu₀ _).mp ((wSeries hu₀).sum (l1EquivR (n + 2) (u - u₀))).2,
      mul_zero, add_zero]
    dsimp only [sqNormW]
    rw [real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ 1 + sqNormW u := by rw [← hpyth]; exact sq_nonneg _
  rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow, ← hpyth, Real.sqrt_sq (norm_nonneg _)]

/-- **Paper I Theorem 1.2(c) (Exact Hellmann–Feynman Fréchet Derivative):**
At every `u ∈ (0, ∞)^{n+2}`, `M_var` has Fréchet derivative `v ↦ ∑ i, v i * J_func i (Fhat hu)`. -/
theorem hellmann_feynman_fderiv {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    HasFDerivAt M_var
      ((mu1CLM hu).comp (l1EquivR (n + 2)).toContinuousLinearMap) u ∧
    (∀ v : Fin (n + 2) → ℝ,
      ((mu1CLM hu).comp (l1EquivR (n + 2)).toContinuousLinearMap) v =
        ∑ i : Fin (n + 2), v i * J_func i (Fhat hu)) := by
  have hps := M_var_hasFPowerSeriesAt hu
  have hfd := hps.hasFDerivAt
  have heq : continuousMultilinearCurryFin1 ℝ (Fin (n + 2) → ℝ) ℝ (M_var_powerSeries hu 1) =
      (mu1CLM hu).comp (l1EquivR (n + 2)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro v
    simp [continuousMultilinearCurryFin1_apply, M_var_powerSeries,
      FormalMultilinearSeries.compContinuousLinearMap_apply,
      FormalMultilinearSeries.add_apply,
      muSeries_one, continuousMultilinearCurryFin1_symm_apply]
  rw [heq] at hfd
  refine ⟨hfd, fun v => ?_⟩
  change ⟪Fhat hu, A_u v (Fhat hu)⟫ = ∑ i : Fin (n + 2), v i * J_func i (Fhat hu)
  exact inner_A_u_self v (Fhat hu)

/-- **Paper I Theorem 1.2(c) (Exact Hellmann–Feynman Coordinate Partial Derivative):**
For every `u ∈ (0, ∞)^{n+2}` and every coordinate `i`, `∂_{u_i} M(u) = J_func i (Fhat hu) > 0`. -/
theorem hellmann_feynman_partial {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (i : Fin (n + 2)) :
    HasDerivAt (fun t : ℝ => M_var (Function.update u i (u i + t))) (J_func i (Fhat hu)) 0 ∧
    0 < J_func i (Fhat hu) := by
  obtain ⟨hfd, hval⟩ := hellmann_feynman_fderiv hu
  have hpath : HasDerivAt (fun t : ℝ => Function.update u i (u i + t)) (Pi.single i (1 : ℝ)) (0 : ℝ) := by
    have heq : (fun t : ℝ => Function.update u i (u i + t)) =
        fun t => u + t • (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) := by
      funext t; ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ))
        ((1 : ℝ) • (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const _
    rw [one_smul] at h1
    exact h1.const_add u
  have h0 : Function.update u i (u i + 0) = u := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have hfd' : HasFDerivAt M_var
      ((mu1CLM hu).comp (l1EquivR (n + 2)).toContinuousLinearMap)
      (Function.update u i (u i + 0)) := by
    rwa [h0]
  have hcomp := hfd'.comp_hasDerivAt (0 : ℝ) hpath
  have heval : ((mu1CLM hu).comp (l1EquivR (n + 2)).toContinuousLinearMap) (Pi.single i 1) =
      J_func i (Fhat hu) := by
    rw [hval]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heval] at hcomp
  refine ⟨hcomp, ?_⟩
  have hcor := cor51_weighted_gap_upper hu
  have hgt : 0 < u i * J_func i (Fhat hu) := by linarith [hcor.1, hcor.2.1, hcor.2.2.1 i]
  nlinarith [hu i]

/-- **Paper I Corollary 5.1 (Derivative Form):**
Restates the universal weighted spectral-gap upper bound directly in terms of the exact partial
derivatives `∂_{u_j} M(u) := deriv (fun t => M_var (Function.update u j (u j + t))) 0`. -/
theorem cor51_weighted_gap_upper_deriv {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    0 < spectralGap hu ∧
    spectralGap hu ≤ M_var u - B_const u ∧
    (∀ j : Fin (n + 2),
      M_var u - B_const u < u j * deriv (fun t : ℝ => M_var (Function.update u j (u j + t))) 0) ∧
    (∃ j : Fin (n + 2),
      u j * deriv (fun t : ℝ => M_var (Function.update u j (u j + t))) 0 ≤ M_var u / ((n + 2 : ℕ) : ℝ)) ∧
    M_var u / ((n + 2 : ℕ) : ℝ) < B_const u / ((n + 1 : ℕ) : ℝ) := by
  have hcor := cor51_weighted_gap_upper hu
  have hder : ∀ j : Fin (n + 2),
      deriv (fun t : ℝ => M_var (Function.update u j (u j + t))) 0 = J_func j (Fhat hu) :=
    fun j => (hellmann_feynman_partial hu j).1.deriv
  simp_rw [hder]
  exact hcor

/-! ## Section 5: Second-Order Reduced-Resolvent Hessian Formula, Nullspace `ℝ u`, and Exact Rank `k - 1` -/

/-- **Paper I Theorem 1.3(a) (Exact Bilinear Second-Order Reduced-Resolvent Formula):**
At every `u ∈ (0, ∞)^{n+2}` and for all `v, w ∈ ℝ^{n+2}`:
`iteratedFDeriv ℝ 2 M_var u ![v, w] = 2 * ⟪Q_⊥ (A_v g), S_u (Q_⊥ (A_w g))⟫`. -/
theorem M_var_second_fderiv_formula {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (v w : Fin (n + 2) → ℝ) :
    iteratedFDeriv ℝ 2 M_var u ![v, w] =
      2 * ⟪(Q_perp hu (A_u v (Fhat hu))).1, (reducedResolvent hu (Q_perp hu (A_u w (Fhat hu)))).1⟫ := by
  obtain ⟨r, hps⟩ := M_var_hasFPowerSeriesAt hu
  rw [hps.iteratedFDeriv_eq_sum_of_completeSpace ![v, w]]
  -- `Equiv.Perm (Fin 2)` has exactly 2 elements: `1` and `Equiv.swap 0 1`!
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hfin2 (σ 0) with h0 | h0
    · left; ext i; fin_cases i
      · simp [h0]
      · rcases hfin2 (σ 1) with h1 | h1
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
        · simp [h1]
    · right; ext i; fin_cases i
      · simp [h0]
      · rcases hfin2 (σ 1) with h1 | h1
        · simp [h1]
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h; simp at this
  rw [hperm2, Finset.sum_pair hne_swap]
  -- Evaluate `M_var_powerSeries hu 2 ![a, b]` for arbitrary `a, b`
  have heval2 : ∀ a b : Fin (n + 2) → ℝ,
      M_var_powerSeries hu 2 ![a, b] =
        ⟪(Q_perp hu (A_u a (Fhat hu))).1, (reducedResolvent hu (Q_perp hu (A_u b (Fhat hu)))).1⟫ := by
    intro a b
    have h0 : M_var_powerSeries hu 2 ![a, b] =
        ⟪Fhat hu, A_u a (reducedResolvent hu (Q_perp hu (A_u b (Fhat hu)))).1⟫ := by
      have hmu2 : muSeries hu 2 =
          consMultilinear (B_to_g0 hu) 1 zero_le_one (B_to_g0_bound hu) (wSeries hu 1) :=
        muSeries_succ_succ hu 0
      simp only [M_var_powerSeries, FormalMultilinearSeries.compContinuousLinearMap_apply,
        FormalMultilinearSeries.add_apply,
        constFormalMultilinearSeries_apply_of_ne_zero (show (2 : ℕ) ≠ 0 by decide),
        zero_add, hmu2, consMultilinear_apply, B_to_g0, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, innerSL_apply_apply, wSeries_one,
        continuousMultilinearCurryFin1_symm_apply, w1CLM, LinearMap.mkContinuous_apply,
        A_pert, l1EquivR, Function.comp_apply]
      rfl
    rw [h0]
    have hsym := A_u_isSymmetric a (Fhat hu) (reducedResolvent hu (Q_perp hu (A_u b (Fhat hu)))).1
    change ⟪A_u a (Fhat hu), (reducedResolvent hu (Q_perp hu (A_u b (Fhat hu)))).1⟫ =
        ⟪Fhat hu, A_u a (reducedResolvent hu (Q_perp hu (A_u b (Fhat hu)))).1⟫ at hsym
    rw [← hsym, ← Q_perp_inner_right hu (A_u a (Fhat hu))]
  have h1 : (fun i : Fin 2 => (![v, w] : Fin 2 → Fin (n + 2) → ℝ) ((1 : Equiv.Perm (Fin 2)) i)) = ![v, w] := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 => (![v, w] : Fin 2 → Fin (n + 2) → ℝ) (Equiv.swap 0 1 i)) = ![w, v] := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2, heval2 v w, heval2 w v]
  have hsym_S := reducedResolvent_symm hu (Q_perp hu (A_u w (Fhat hu))) (Q_perp hu (A_u v (Fhat hu)))
  rw [← hsym_S, real_inner_comm (Q_perp hu (A_u v (Fhat hu))).1]
  ring

/-- Coercive positive-semidefiniteness of the second derivative:
`iteratedFDeriv ℝ 2 M_var u ![v, v] ≥ (2 / M_var u) * ‖Q_perp hu (A_u v (Fhat hu))‖^2 ≥ 0`. -/
theorem M_var_second_fderiv_coercive {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (v : Fin (n + 2) → ℝ) :
    (2 / M_var u) * ‖(Q_perp hu (A_u v (Fhat hu))).1‖ ^ 2 ≤ iteratedFDeriv ℝ 2 M_var u ![v, v] ∧
    0 ≤ iteratedFDeriv ℝ 2 M_var u ![v, v] := by
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  rw [M_var_second_fderiv_formula hu v v]
  have hcoerc := reducedResolvent_coercive hu (Q_perp hu (A_u v (Fhat hu)))
  have h1 : (2 / M_var u) * ‖(Q_perp hu (A_u v (Fhat hu))).1‖ ^ 2 ≤
      2 * ⟪(Q_perp hu (A_u v (Fhat hu))).1, (reducedResolvent hu (Q_perp hu (A_u v (Fhat hu)))).1⟫ := by
    have : (2 / M_var u) * ‖(Q_perp hu (A_u v (Fhat hu))).1‖ ^ 2 =
        2 * ((M_var u)⁻¹ * ‖(Q_perp hu (A_u v (Fhat hu))).1‖ ^ 2) := by
      rw [div_eq_mul_inv, mul_assoc]
    rw [this]; linarith
  exact ⟨h1, le_trans (mul_nonneg (div_nonneg zero_le_two (le_of_lt hM_pos)) (sq_nonneg _)) h1⟩

/-- Exact directional second derivative along `t ↦ M_var (u + t • v)` equals `iteratedFDeriv ℝ 2 M_var u ![v, v]`. -/
theorem M_var_second_deriv_along_ray {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (v : Fin (n + 2) → ℝ) :
    deriv (deriv (fun t : ℝ => M_var (u + t • v))) 0 =
      2 * ⟪(Q_perp hu (A_u v (Fhat hu))).1, (reducedResolvent hu (Q_perp hu (A_u v (Fhat hu)))).1⟫ := by
  let ray : ℝ →L[ℝ] (Fin (n + 2) → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hray_eq : (fun t : ℝ => M_var (u + t • v)) = fun t => M_var (u + ray t) := by
    funext t; simp [ray]
  obtain ⟨r, hps⟩ := M_var_hasFPowerSeriesAt hu
  -- Pull `hps` back to a 1D power series `p1` around `0 : ℝ`!
  have hps_shift : HasFPowerSeriesOnBall (fun h : Fin (n + 2) → ℝ => M_var (u + h))
      (M_var_powerSeries hu) (ray 0) r := by
    have h1 := hps.comp_sub (-u)
    have hfun : (fun z : Fin (n + 2) → ℝ => M_var (z - -u)) = fun h => M_var (u + h) := by
      funext h; congr 1; rw [sub_neg_eq_add]; exact add_comm h u
    have hpt : u + -u = ray 0 := by rw [add_neg_cancel, map_zero]
    rwa [hfun, hpt] at h1
  have hps_1d : HasFPowerSeriesAt (fun t : ℝ => M_var (u + t • v))
      ((M_var_powerSeries hu).compContinuousLinearMap ray) 0 := by
    have hcomp := hps_shift.compContinuousLinearMap (u := ray)
    simpa only [Function.comp_def, ← hray_eq] using hcomp.hasFPowerSeriesAt
  obtain ⟨r1, hps1⟩ := hps_1d
  -- In 1D, `deriv (deriv f) 0 = iteratedDeriv 2 f 0 = iteratedFDeriv ℝ 2 f 0 ![1, 1] = 2 * p1 2 ![1, 1]`!
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hiter_eq : iteratedFDeriv ℝ 2 (fun t : ℝ => M_var (u + t • v)) 0 ![1, 1] =
      iteratedFDeriv ℝ 2 M_var u ![v, v] := by
    rw [hps1.iteratedFDeriv_eq_sum_of_completeSpace ![1, 1],
      hps.iteratedFDeriv_eq_sum_of_completeSpace ![v, v]]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1; funext i
    have h1 : (![1, 1] : Fin 2 → ℝ) (σ i) = 1 := by
      rcases hfin2 (σ i) with hσ | hσ <;> simp [hσ]
    have h2 : (![v, v] : Fin 2 → Fin (n + 2) → ℝ) (σ i) = v := by
      rcases hfin2 (σ i) with hσ | hσ <;> simp [hσ]
    simp [ray, h1, h2]
  have hdd : deriv (deriv (fun t : ℝ => M_var (u + t • v))) 0 =
      iteratedFDeriv ℝ 2 (fun t : ℝ => M_var (u + t • v)) 0 ![1, 1] := by
    have h11 : (![1, 1] : Fin 2 → ℝ) = fun _ => 1 := by funext i; fin_cases i <;> rfl
    rw [h11, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hdd, hiter_eq, M_var_second_fderiv_formula hu v v]

/-- The Hessian linear map `∇² M(u) : ℝ^{n+2} →ₗ[ℝ] ℝ^{n+2}` defined by
`(hessianMap hu v) i := iteratedFDeriv ℝ 2 M_var u ![Pi.single i 1, v]`. -/
noncomputable def hessianMap {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun v i := iteratedFDeriv ℝ 2 M_var u ![Pi.single i 1, v]
  map_add' v₁ v₂ := by
    funext i
    simp only [Pi.add_apply, M_var_second_fderiv_formula hu]
    have hA : A_u (v₁ + v₂) (Fhat hu) = A_u v₁ (Fhat hu) + A_u v₂ (Fhat hu) := by
      simp only [A_u, FunLike.coe_sum, Finset.sum_apply, smul_apply, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => add_smul _ _ _
    rw [hA, map_add, map_add, Submodule.coe_add, inner_add_right, mul_add]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, M_var_second_fderiv_formula hu]
    have hA : A_u (c • v) (Fhat hu) = c • A_u v (Fhat hu) := by
      simp only [A_u, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    rw [hA, map_smul, map_smul, SetLike.val_smul, real_inner_smul_right]; ring

lemma hessianMap_bilin {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (w v : Fin (n + 2) → ℝ) :
    ∑ i : Fin (n + 2), w i * hessianMap hu v i = iteratedFDeriv ℝ 2 M_var u ![w, v] := by
  simp only [hessianMap, LinearMap.coe_mk, AddHom.coe_mk, M_var_second_fderiv_formula hu]
  have hdecomp : A_u w (Fhat hu) = ∑ i : Fin (n + 2), w i • A_u (Pi.single i 1) (Fhat hu) := by
    simp only [A_u, FunLike.coe_sum, Finset.sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdecomp, map_sum, Submodule.coe_sum, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SetLike.val_smul, real_inner_smul_left]; ring

/-- **Paper I Theorem 1.3(a) (Exact Hessian Nullspace and Rank `k - 1`):**
For every `k = n + 2 ≥ 2` and `u ∈ (0, ∞)^{n+2}`:
1. Positive semidefinite: `∀ v, 0 ≤ iteratedFDeriv ℝ 2 M_var u ![v, v]`;
2. Exact quadratic nullspace: `∀ v, iteratedFDeriv ℝ 2 M_var u ![v, v] = 0 ↔ ∃ c : ℝ, v = c • u`;
3. Exact kernel: `LinearMap.ker (hessianMap hu) = Submodule.span ℝ {u}`;
4. Exact rank `k - 1`: `Module.finrank ℝ (LinearMap.range (hessianMap hu)) = n + 1`. -/
theorem M_var_hessian_psd_ker_rank {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    (∀ v : Fin (n + 2) → ℝ, 0 ≤ iteratedFDeriv ℝ 2 M_var u ![v, v]) ∧
    (∀ v : Fin (n + 2) → ℝ, iteratedFDeriv ℝ 2 M_var u ![v, v] = 0 ↔ ∃ c : ℝ, v = c • u) ∧
    LinearMap.ker (hessianMap hu) = Submodule.span ℝ {u} ∧
    Module.finrank ℝ (LinearMap.range (hessianMap hu)) = n + 1 := by
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  -- 1. PSD
  have hpsd : ∀ v, 0 ≤ iteratedFDeriv ℝ 2 M_var u ![v, v] := fun v =>
    (M_var_second_fderiv_coercive hu v).2
  -- 2. Quadratic nullspace `D_v^2 M(u) = 0 ↔ ∃ c, v = c • u`
  have hnull : ∀ v : Fin (n + 2) → ℝ,
      iteratedFDeriv ℝ 2 M_var u ![v, v] = 0 ↔ ∃ c : ℝ, v = c • u := by
    intro v
    constructor
    · intro h0
      have hcoerc := (M_var_second_fderiv_coercive hu v).1
      rw [h0] at hcoerc
      have hnorm0 : ‖(Q_perp hu (A_u v (Fhat hu))).1‖ = 0 := by
        have hsq0 : ‖(Q_perp hu (A_u v (Fhat hu))).1‖ ^ 2 ≤ 0 := by
          have hpos : 0 < 2 / M_var u := div_pos two_pos hM_pos
          nlinarith
        exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      have hq0 : (Q_perp hu (A_u v (Fhat hu))).1 = 0 := norm_eq_zero.mp hnorm0
      rw [Q_perp_coe, sub_eq_zero] at hq0
      -- `A_u v (Fhat hu) = c₀ • Fhat hu`; lift to continuous positive `gC` and evaluate at simplex vertices!
      set c₀ : ℝ := ⟪A_u v (Fhat hu), Fhat hu⟫
      obtain ⟨gC, hgC_pos, hgC_eig_C, _, hgC_ne, hgC_eig_L2⟩ :=
        maximizer_continuous_pos_lipschitz (n + 1) u hu
      have hF_ne : Fhat hu ≠ 0 := by
        intro hz; have := (Fhat_spec hu).1; rw [hz, norm_zero] at this; norm_num at this
      obtain ⟨α, hα_eq⟩ := maximizer_unique hu hF_ne hgC_eig_L2 (Fhat_spec hu).2.2
      have hα_ne : α ≠ 0 := fun hz => hgC_ne (by rw [hα_eq, hz, zero_smul])
      have hgC_eig_v_L2 : A_u v (toL2 gC) = c₀ • toL2 gC := by
        rw [hα_eq, map_smul, hq0, smul_comm]
      have hgC_eig_v_C : A_u_C v gC = c₀ • gC :=
        toL2_injective (by rw [toL2_A_u_C, map_smul]; exact hgC_eig_v_L2)
      refine ⟨c₀ / M_var u, ?_⟩
      ext j
      have hev_u : u j * A_C_op j gC (simplexVertex j) = M_var u * gC (simplexVertex j) := by
        rw [← A_u_C_vertex u gC j, hgC_eig_C]; rfl
      have hev_v : v j * A_C_op j gC (simplexVertex j) = c₀ * gC (simplexVertex j) := by
        rw [← A_u_C_vertex v gC j, hgC_eig_v_C]; rfl
      have hAj_pos : 0 < A_C_op j gC (simplexVertex j) := by
        have hprod : 0 < u j * A_C_op j gC (simplexVertex j) := by
          rw [hev_u]; exact mul_pos hM_pos (hgC_pos (simplexVertex j))
        nlinarith [hu j]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 : v j * (M_var u * A_C_op j gC (simplexVertex j)) =
          c₀ * u j * A_C_op j gC (simplexVertex j) := by
        calc v j * (M_var u * A_C_op j gC (simplexVertex j))
            = M_var u * (v j * A_C_op j gC (simplexVertex j)) := by ring
          _ = M_var u * (c₀ * gC (simplexVertex j)) := by rw [hev_v]
          _ = c₀ * (M_var u * gC (simplexVertex j)) := by ring
          _ = c₀ * (u j * A_C_op j gC (simplexVertex j)) := by rw [← hev_u]
          _ = c₀ * u j * A_C_op j gC (simplexVertex j) := by ring
      have h2 : v j * M_var u = c₀ * u j := by
        have h3 : (v j * M_var u - c₀ * u j) * A_C_op j gC (simplexVertex j) = 0 := by linarith
        linarith [(mul_eq_zero.mp h3).resolve_right (ne_of_gt hAj_pos)]
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hM_pos)]
      exact h2
    · rintro ⟨c, rfl⟩
      have hAv : A_u (c • u) (Fhat hu) = (c * M_var u) • Fhat hu := by
        have h1 : A_u (c • u) (Fhat hu) = c • A_u u (Fhat hu) := by
          simp only [A_u, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
        rw [h1, (Fhat_spec hu).2.2, smul_smul]
      have hq0 : Q_perp hu (A_u (c • u) (Fhat hu)) = 0 := by
        apply Subtype.ext
        rw [Q_perp_coe, hAv, real_inner_smul_left, real_inner_self_eq_norm_sq,
          (Fhat_spec hu).1, one_pow, mul_one, sub_self]; rfl
      rw [M_var_second_fderiv_formula hu, hq0, map_zero]
      simp
  -- 3. Kernel `LinearMap.ker (hessianMap hu) = Submodule.span ℝ {u}`
  have hker : LinearMap.ker (hessianMap hu) = Submodule.span ℝ {u} := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hv0
      have hquad : iteratedFDeriv ℝ 2 M_var u ![v, v] = 0 := by
        rw [← hessianMap_bilin hu v v, hv0]; simp
      obtain ⟨c, hc⟩ := (hnull v).mp hquad
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      ext i
      change iteratedFDeriv ℝ 2 M_var u ![Pi.single i 1, c • u] = 0
      rw [M_var_second_fderiv_formula hu]
      have hAv : A_u (c • u) (Fhat hu) = (c * M_var u) • Fhat hu := by
        have h1 : A_u (c • u) (Fhat hu) = c • A_u u (Fhat hu) := by
          simp only [A_u, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
        rw [h1, (Fhat_spec hu).2.2, smul_smul]
      have hq0 : Q_perp hu (A_u (c • u) (Fhat hu)) = 0 := by
        apply Subtype.ext
        rw [Q_perp_coe, hAv, real_inner_smul_left, real_inner_self_eq_norm_sq,
          (Fhat_spec hu).1, one_pow, mul_one, sub_self]; rfl
      rw [hq0, map_zero]; simp
  -- 4. Exact rank `k - 1 = n + 1` by rank-nullity!
  have hrank : Module.finrank ℝ (LinearMap.range (hessianMap hu)) = n + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (hessianMap hu)
    have hdom : Module.finrank ℝ (Fin (n + 2) → ℝ) = n + 2 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hu_ne : u ≠ 0 := fun h0 => by
      have := hu 0; rw [h0] at this; exact lt_irrefl 0 this
    have hker_dim : Module.finrank ℝ (LinearMap.ker (hessianMap hu)) = 1 := by
      rw [hker, finrank_span_singleton hu_ne]
    omega
  exact ⟨hpsd, hnull, hker, hrank⟩

end MaynardTaoAnalytic
