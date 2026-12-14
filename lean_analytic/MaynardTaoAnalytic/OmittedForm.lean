module

public import MaynardTaoAnalytic.EigenParts
public import MaynardTaoAnalytic.FiberTests

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! One-coordinate test of the deficit. For a multiplier h between
zero and one depending only on coordinate i, the omitted form on hf
is bounded by the same form on √h f. -/
open Moments Finset
variable {n : ℕ} {T m : ℝ} {h : Vec (n+1) → ℝ}

def defect (T : ℝ) (f : L2Simplex (n+1)) :=
  T*‖f‖^2 - ⟪f,A_u (units (n+1)) f⟫

def omitForm (T : ℝ) (i : Fin (n+1)) (f g : L2Simplex (n+1)) :=
  T*⟪f,g⟫ - (⟪f,A_u (units (n+1)) g⟫ - ⟪f,A_op i g⟫)

lemma defect_nonneg (ht : T = Mk_val (n+1)) (f : L2Simplex (n+1)) : 0 ≤ defect T f := by
  rw [ht,defect,sub_nonneg];exact inner_A_u_le_M_var _ _

lemma omitted_test (i : Fin (n+1)) (hh : Test h) (hc : ∀ j,j ≠ i → Fixed j h)
    (T : ℝ) (f : L2Simplex (n+1)) :
    omitForm T i (hh.act f) f = omitForm T i (hh.sqrt.act f) (hh.sqrt.act f) := by
  have h₁ : ∀ v w : L2Simplex (n+1), ⟪v,A_u (units (n+1)) w⟫-⟪v,A_op i w⟫ =
      ∑ j ∈ univ.erase i,⟪v,A_op j w⟫ := by
    intro v w
    simp only [units,A_u,sum_apply,one_smul,inner_sum]
    rw [← add_sum_erase _ _ (mem_univ i)];ring
  rw [omitForm,omitForm,h₁,h₁,hh.diag,real_inner_self_eq_norm_sq,hh.sqrt_norm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [inner_A_op_self,test_diag_fixed hh (hc _ (mem_erase.mp hj).1),hh.pair]

lemma omitted_defect (T : ℝ) (i : Fin (n+1)) (g : L2Simplex (n+1)) :
    defect T g ≤ omitForm T i g g := by
  rw [omitForm,real_inner_self_eq_norm_sq,inner_A_op_self,defect]
  linarith [show 0 ≤ J_func i g from integral_nonneg fun _ => sq_nonneg _]

lemma omit_le (ht : T = Mk_val (n+1)) (i : Fin (n+1)) (hh : Test h)
    (hc : ∀ j,j ≠ i → Fixed j h) (f : L2Simplex (n+1)) :
    defect T (hh.act f) ≤ omitForm T i (hh.act f) f := by
  let k := fun x => h x - h x^2
  have hk : Test k := by
    refine ⟨hh.meas.sub (hh.meas.pow_const _),fun x hx => ?_⟩
    obtain ⟨h₁,h₂⟩ := hh.range x hx
    unfold k;constructor <;> nlinarith
  have hc' : ∀ j,j ≠ i → Fixed j k :=
    fun j hj x t => by unfold k;rw [hc j hj]
  have hz := (defect_nonneg ht (hk.sqrt.act f)).trans (omitted_defect T i _)
  rw [← omitted_test i hk hc'] at hz
  have he : hk.act f = hh.act f - (hh.pow 2).act f := by
    apply Lp.ext
    filter_upwards [hk.ae f,hh.ae f,(hh.pow 2).ae f,Lp.coeFn_sub (hh.act f) ((hh.pow 2).act f)]
      with x h₁ h₂ h₃ h₄
    simp only [h₁,h₄,Pi.sub_apply,h₂,h₃,k,sub_mul]
  have hs : (hh.pow 2).sqrt.act f = hh.act f := by
    apply Lp.ext
    filter_upwards [(hh.pow 2).sqrt.ae f,hh.ae f,ae_restrict_mem (simplex_measurableSet _)] with x hx hy hm
    rw [hx,hy,Real.sqrt_sq (hh.range x hm).1]
  have heq : omitForm T i (hk.act f) f =
      omitForm T i (hh.act f) f - omitForm T i (hh.act f) (hh.act f) := by
    rw [he,show omitForm T i (hh.act f - (hh.pow 2).act f) f =
          omitForm T i (hh.act f) f - omitForm T i ((hh.pow 2).act f) f by
            simp only [omitForm,inner_sub_left];ring,
      omitted_test i (hh.pow 2) (fun j hj => (hc j hj).pow 2),hs]
  rw [heq] at hz
  exact (omitted_defect T i _).trans (sub_nonneg.mp hz)

lemma omit_slice (hm : m = Mk_val n) (T : ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    (T-m)*‖f‖^2 + m*coordMass f i ≤ omitForm T i f f := by
  let σ := Equiv.swap i (Fin.last n)
  have he : ⟪f,A_u (units (n+1)) f⟫ = ∑ j,J_func j (permL2 σ f) := by
    rw [inner_A_u_self];simp only [units,one_mul]
    exact Fintype.sum_equiv σ _ _ fun j => by rw [J_func_permL2,Equiv.symm_apply_apply]
  have hs := slicing_loss (u:=fun _ : Fin n => (1:ℝ)) (fun _ => zero_le_one) (permL2 σ f)
  have hσ : σ.symm (Fin.last n) = i := Equiv.swap_apply_right _ _
  rw [permL2_norm,coordMass_perm,hσ,M_var_any_ones,← hm] at hs
  simp only [one_mul] at hs
  rw [omitForm,he,Fin.sum_univ_castSucc,inner_A_op_self,J_func_permL2,hσ,real_inner_self_eq_norm_sq]
  linarith

end
end MaynardTaoAnalytic.Gap

