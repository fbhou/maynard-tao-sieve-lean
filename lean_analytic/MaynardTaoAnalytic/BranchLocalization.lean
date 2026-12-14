module

public import MaynardTaoAnalytic.BandMean

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Localizing the nonnegative pieces of a second eigenvector.
The reference multiplier can omit the current summand of the average. -/
open Moments Finset
variable {n : ℕ} {f : L2Simplex (n+1)} {lam T : ℝ} {h : Vec (n+1) → ℝ}

lemma Branch.lower (hf : Branch lam f) (hh : Test h) :
    lam*E f h ≤ ∑ i,mix f (A_op i f) h := by
  have he : (∑ i,mix f (A_op i f) h) = ⟪hh.act f,A_u (units (n+1)) f⟫ := by
    simp only [hh.pair,units,A_u,sum_apply,one_smul,inner_sum]
  rw [he,E,← integral_const_mul,L2.inner_def]
  refine integral_mono_ae ((hh.ev_int f).const_mul _) (L2.integrable_inner _ _) ?_
  filter_upwards [hf.subeig,hf.pos,hh.ae f,ae_restrict_mem (simplex_measurableSet _)]
    with x hx hy hz ht
  rw [Real.inner_apply,hz]
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg (hh.range _ ht).1 hy)]

lemma Branch.energy (hf : Branch lam f) : lam ≤ ⟪f,A_u (units (n+1)) f⟫ := by
  have h : lam*‖f‖^2 ≤ ⟪f,A_u (units (n+1)) f⟫ := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_smul_right,L2.inner_def,L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [hf.subeig,hf.pos,Lp.coeFn_smul lam f] with x hx hy hz
    simp only [Real.inner_apply,hz,Pi.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hx hy
  simpa only [hf.unit,one_pow,mul_one] using h

lemma Branch.defect (hf : Branch lam f) (T : ℝ) : Gap.defect T f ≤ T-lam := by
  rw [Gap.defect,hf.unit,one_pow,mul_one];exact sub_le_sub_left hf.energy _

lemma Branch.abs_energy (hf : Branch lam f) (i : Fin (n+1)) :
    ab f (A_op i f) (fun _ => 1) = J_func i f := by
  rw [← inner_A_op_self,L2.inner_def,ab]
  refine integral_congr_ae ?_
  filter_upwards [hf.pos,A_op_nonneg_of_nonneg i hf.pos] with x hx hy
  rw [Real.inner_apply,one_mul,abs_of_nonneg (mul_nonneg hx hy)]

lemma Branch.localize (hf : Branch lam f) (ht : T = Mk_val (n+1))
    (hh : Test h) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ i,∃ k,Test k ∧ Fixed i k ∧ ∀ x ∈ simplex (n+1),(h x-k x)^2 ≤ L) :
    Gap.defect T (hh.act f) ≤ (T-lam)*‖hh.act f‖^2 + L*T := by
  have hv : Test (fun _ : Vec (n+1) => (1:ℝ)) :=
    ⟨measurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have he : ∑ i,(mix f (A_op i f) (fun x => h x^2)-J_func i (hh.act f)) ≤
      ∑ i,L*J_func i f := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨k,hk,hfix,hb⟩ := hc i
    rw [← hf.abs_energy i]
    exact test_localize hh hk hfix hv (by simpa only [mul_one] using hb) f
  have hq := inner_A_u_le_M_var (units (n+1)) f
  change ⟪f,A_u (units (n+1)) f⟫ ≤ Mk_val (n+1)*‖f‖^2 at hq
  rw [← ht,inner_A_u_self,hf.unit,one_pow,mul_one] at hq
  simp only [units,one_mul] at hq
  rw [sum_sub_distrib,← mul_sum] at he
  rw [Gap.defect,inner_A_u_self,hh.norm]
  simp only [units,one_mul]
  linarith only [hf.lower (hh.pow 2),he,mul_le_mul_of_nonneg_left hq hL]

lemma test_mass (hf : ‖f‖ = 1) (hh : Test h) : E f h ≤ 1 := by
  have hu : Test (fun _ : Vec (n+1) => (1:ℝ)) :=
    ⟨measurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  refine (hh.mono f hu (fun x hx => (hh.range x hx).2)).trans_eq ?_
  have ht : E f (fun _ => 1) = ‖f‖^2 := by
    rw [E,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,one_mul,sq]
  rw [ht,hf,one_pow]

end
end MaynardTaoAnalytic.Gap

