module

public import BridgeShrink

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Approximation of a signed eigenvector by a difference of positive
monotone profiles. Only the incomplete words are discarded. -/

variable {n : ℕ}

def whole (lam : ℝ) (k : ℕ) (f : L2Simplex (n+2)) :=
  (lam^k)⁻¹ • C_to_C (units (n+2)) k f

lemma whole_order {f : L2Simplex (n+2)}
    (hp : 0 ≤ᵐ[μSimplex (n+2)] (f : Vec (n+2) → ℝ)) (k : ℕ) {lam : ℝ} (hl : 0 < lam) :
    Ordered (whole lam k f) := complete_order hp k _ hl

def missed (n k : ℕ) (lam : ℝ) :=
  (↑(n+2:ℕ):ℝ) * (Mk_val (n+1) / lam)^k

lemma whole_error (f : L2Simplex (n+2)) (hf : ‖f‖ ≤ 1) (k : ℕ)
    {lam : ℝ} (hl : 0 < lam) :
    ‖(lam^k)⁻¹ • ((A_u (units (n+2)))^k) f-toL2 (whole lam k f)‖ ≤ missed n k lam := by
  rw [whole,map_smul,toL2_C_to_C,A_u_pow_eq_C_add_R,add_apply,smul_add,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (lam^k)⁻¹)]
  have hr := R_op_norm_le (u:=units (n+2)) (fun _ => zero_le_one) k
  rw [boundary] at hr
  have h := ((R_op (units (n+2)) k).le_opNorm f).trans
    (mul_le_of_le_one_right (norm_nonneg _) hf)
  refine (mul_le_mul_of_nonneg_left (h.trans hr) (by positivity : 0 ≤ (lam^k)⁻¹)).trans_eq ?_
  rw [missed,Nat.cast_add,Nat.cast_ofNat,div_pow]
  ring

lemma whole_norm (f : L2Simplex (n+2)) (hf : ‖f‖ ≤ 1) (k : ℕ) {lam : ℝ}
    (hl : 0 < lam) (ha : (Mk_val (n+2)/lam)^k ≤ 2) (hb : missed n k lam ≤ 1) :
    ‖toL2 (whole lam k f)‖ ≤ 3 := by
  let A := A_u (units (n+2))
  have hp : ∀ j : ℕ,‖(A^j) f‖ ≤ (Mk_val (n+2))^j := by
    intro j
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,pow_succ']
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  let x := (lam^k)⁻¹ • (A^k) f
  have hx : ‖x‖ ≤ 2 := by
    unfold x
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (lam^k)⁻¹)]
    rw [div_pow,div_eq_inv_mul] at ha
    exact (mul_le_mul_of_nonneg_left (hp k) (by positivity : 0 ≤ (lam^k)⁻¹)).trans ha
  have hy : ‖x-toL2 (whole lam k f)‖ ≤ 1 := (whole_error f hf k hl).trans hb
  linarith only [hx,hy,norm_le_norm_sub_add (toL2 (whole lam k f)) x,
    norm_sub_rev (toL2 (whole lam k f)) x]

lemma positive_pair (f : L2Simplex (n+2)) (hf : ‖f‖ = 1) :
    ∃ p q : L2Simplex (n+2), (0 ≤ᵐ[μSimplex (n+2)] (p : Vec (n+2) → ℝ)) ∧
      (0 ≤ᵐ[μSimplex (n+2)] (q : Vec (n+2) → ℝ)) ∧ ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 ∧ f=p-q := by
  have hp (g : L2Simplex (n+2)) : 0 ≤ᵐ[μSimplex (n+2)]
      (Lp.posPart g : Vec (n+2) → ℝ) := by
    filter_upwards [Lp.coeFn_posPart g] with x hx
    rw [hx]
    exact le_max_right _ _
  have hd (g : L2Simplex (n+2)) : ‖Lp.posPart g‖ ≤ ‖g‖ := by
    rw [← absL2_norm g]
    apply L2Simplex.norm_le_of_abs_le_ae
    filter_upwards [Lp.coeFn_posPart g,absL2_ae_eq g] with x hx hy
    rw [hx,hy]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨Lp.posPart f,Lp.posPart (-f),hp _,hp _,(hd f).trans_eq hf,
    (hd (-f)).trans_eq ((norm_neg f).trans hf),?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Lp.posPart f) (Lp.posPart (-f)),
    Lp.coeFn_posPart f,Lp.coeFn_posPart (-f),Lp.coeFn_neg f] with x hx hy hz he
  rw [hx,Pi.sub_apply,hy,hz,he,Pi.neg_apply]
  rcases le_total (f x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem signed_pair {f : CSimplex (n+2)} (hf : ‖toL2 f‖ = 1)
    {lam : ℝ} (hl : 0 < lam) (he : A_u (units (n+2)) (toL2 f) = lam • toL2 f)
    (k : ℕ) (ha : (Mk_val (n+2)/lam)^k ≤ 2) (hb : missed n k lam ≤ 1) :
    ∃ p q : CSimplex (n+2), Ordered p ∧ Ordered q ∧ ‖toL2 p‖ ≤ 3 ∧ ‖toL2 q‖ ≤ 3 ∧
      ‖toL2 f-toL2 (p-q)‖ ≤ missed n k lam := by
  obtain ⟨p,q,hp,hq,hp',hq',h⟩ := positive_pair _ hf
  refine ⟨whole lam k p,whole lam k q,whole_order hp _ hl,whole_order hq _ hl,
    whole_norm p hp' k hl ha hb,whole_norm q hq' k hl ha hb,?_⟩
  have hv (l : ℕ) : (A_u (units (n+2)) ^ l) (toL2 f) = lam^l • toL2 f := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,mul_apply_eq_comp,he,map_smul,ih,smul_smul,pow_succ']
  have hx := whole_error (toL2 f) hf.le k hl
  rw [hv,inv_smul_smul₀ (pow_ne_zero _ hl.ne')] at hx
  have hw : whole lam k (toL2 f) = whole lam k p - whole lam k q := by
    rw [h,whole,map_sub,smul_sub];rfl
  rwa [hw] at hx

end
end XorOpenProblems.Bridge
