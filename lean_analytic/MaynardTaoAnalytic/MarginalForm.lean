module

public import MaynardTaoAnalytic.PairMarginal

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The excess above the identity in the symmetric marginal space. -/
open Relative Gap Finset
variable {n : ℕ} {F : Vec (n+1) → ℝ}

def interaction (i : Fin n) (h : Vec n → ℝ) (x : Vec n) :=
  crossTerm i h x-x i*h x^2
def marginalQ (h : Vec n → ℝ) := ∑ i,∫ x,interaction i h x

lemma coord_sq {h : Vec n → ℝ} (hh : Fit 1 h) (i : Fin n) :
    Integrable (fun x => x i*h x^2) := by
  have hm : Measurable (fun x => x i*h x^2) :=
    (measurable_pi_apply i).mul (hh.meas.pow_const _)
  refine hh.square.mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : h x = 0
  · simp [hx]
  have hi := simplex_subset_unitCube _ (hh.supp x hx) i trivial
  rw [Real.norm_of_nonneg (mul_nonneg hi.1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) hi.2

lemma mass_J (hf : Fit 1 F) :
    mass (marginal F) = J_func (Fin.last n) hf.trial.lift := by
  rw [← hf.energy_last,hf.trial.energy_eq,inner_A_op_self]

lemma marginal_identity (hF : Symmetric F) :
    let f := hF.toFit.trial.lift
    ⟪A_op (Fin.last n) f,A_u (units (n+1)) f⟫ = mass (marginal F) + marginalQ (marginal F) := by
  intro f
  let h := marginal F
  have hj (i : Fin n) : Integrable (crossTerm i h) ∧
      (∫ x,crossTerm i h x) = ⟪A_op (Fin.last n) f,A_op i.castSucc f⟫ := by
    rw [← trace_other hF i];exact trace_integral hF.toFit _
  have hh := hF.toFit.marg
  have hk (i : Fin n) (_ : i ∈ univ) := coord_sq hh i
  have hs : (∫ x,tracePair F (Fin.last n) x) = mass h - ∑ i,∫ x,x i*h x^2 := by
    rw [← integral_finsetSum _ hk,mass,← integral_sub hh.square (integrable_finsetSum _ hk)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [trace_last hF.toFit,← sum_mul]
    unfold remLen;ring
  have he (i : Fin n) : (∫ x,interaction i h x) =
      ⟪A_op (Fin.last n) f,A_op i.castSucc f⟫ - ∫ x,x i*h x^2 := by
    unfold interaction
    rw [integral_sub (hj i).1 (coord_sq hh i),(hj i).2]
  simp only [A_u,units,sum_apply,one_smul,inner_sum]
  rw [Fin.sum_univ_castSucc,← (trace_integral hF.toFit (Fin.last n)).2,hs,marginalQ]
  change _ = mass h + ∑ i,∫ x,interaction i h x
  simp_rw [he]
  rw [sum_sub_distrib]
  unfold f h;ring

lemma same_line_pair {f g : L2Simplex (n+1)}
    (hf : ∀ σ,permL2 σ f = f) (hg : ∀ σ,permL2 σ g = g) (i j : Fin (n+1)) :
    ⟪A_op i f,g⟫ = ⟪A_op j f,g⟫ := by
  let σ := Equiv.swap i j
  have h := A_op_permL2 j σ f
  rw [hf,show σ.symm j = i from Equiv.swap_apply_right _ _] at h
  exact (permL2_inner σ (A_op i f) g).symm.trans (by rw [← h,hg])

lemma sum_line_pair {f g : L2Simplex (n+1)}
    (hf : ∀ σ,permL2 σ f = f) (hg : ∀ σ,permL2 σ g = g) :
    ⟪A_u (units (n+1)) f,g⟫ = (↑(n+1:ℕ):ℝ)*⟪A_op (Fin.last n) f,g⟫ := by
  simp only [A_u,units,sum_apply,one_smul,sum_inner]
  rw [sum_congr rfl (fun i _ => same_line_pair hf hg i (Fin.last n)),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem symmetric_form (hF : Symmetric F) :
    let f := hF.toFit.trial.lift
    ‖A_u (units (n+1)) f‖^2 =
      (↑(n+1:ℕ):ℝ)*(mass (marginal F) + marginalQ (marginal F)) ∧
    ⟪A_u (units (n+1)) f,f⟫ = (↑(n+1:ℕ):ℝ)*mass (marginal F) := by
  intro f
  have hs := hF.perm
  have he (σ) : permL2 σ (A_u (units (n+1)) f) = A_u (units (n+1)) f := by
    have hh := A_u_permL2 (units (n+1)) σ f
    rw [hs] at hh;exact hh.symm
  rw [← real_inner_self_eq_norm_sq,sum_line_pair hs he,sum_line_pair hs hs,marginal_identity hF]
  refine ⟨rfl,?_⟩
  rw [real_inner_comm,inner_A_op_self,mass_J hF.toFit]

end
end MaynardTaoAnalytic.Low

