module

public import MaynardTaoAnalytic.TupleWeights

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A slice inequality for a tuple, without a distinctness
requirement. The bound counts a repeated index with its multiplicity. -/
open Finset
variable {n p : ℕ} {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q : ℝ}

lemma slice_test (hu : ∀ i,0 ≤ u i) {h : Vec (n+1) → ℝ} (hh : Test h)
    (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    let g := hh.sqrt.act f
    M_var u * E f (fun x => x i * h x) ≤
      M_var u * E f h - ⟪g,A_u u g⟫ + u i*J_func i g := by
  intro g
  have he : coordMass g i = E f (fun x => x i*h x) := by
    rw [coordMass,E]
    apply integral_congr_ae
    filter_upwards [hh.sqrt.ae f,ae_restrict_mem (simplex_measurableSet _)] with x h₁ hx
    change g x = _ at h₁
    rw [h₁,mul_pow,Real.sq_sqrt (hh.range x hx).1];ring
  have h := slice_away hu i g
  rw [show ‖g‖^2 = E f _ from hh.sqrt_norm f,he] at h
  linarith

lemma tuple_commute (hu : ∀ i, 0 ≤ u i) (he : A_u u f = q • f)
    (I : Picks (n+1) p) (a : Fin (p+1)) :
    let h := divided I
    let g := (divided_test I).sqrt.act f
    q*E f h + u (I a)*J_func (I a) g ≤ ⟪g,A_u u g⟫ +
      ∑ j,u (I j)*ab f (A_op (I j) f) h := by
  intro h g
  let b (i : Fin (n+1)) := u i*ab f (A_op i f) h
  have hh : Test h := divided_test I
  have hb (i) : 0 ≤ b i := mul_nonneg (hu i) (hh.ab_pos _ _)
  have hi (i : Fin (n+1)) :
      u i * mix f (A_op i f) h + (if i = I a then u i * J_func i g else 0) ≤
      u i * J_func i g + ∑ j,if i = I j then b i else 0 := by
    by_cases hj : i ∈ Set.range I
    · obtain ⟨j,rfl⟩ := hj
      have hsum : b (I j) ≤ ∑ l,if I j = I l then b (I j) else 0 := by
        have h := single_le_sum (s:=univ)
          (f:=fun l => if I j = I l then b (I j) else 0)
          (fun l _ => by split <;> first | exact hb _ | exact le_rfl) (mem_univ j)
        simpa using h
      have h₁ : u (I j)*mix f (A_op (I j) f) h ≤ b (I j) :=
        mul_le_mul_of_nonneg_left (hh.mix_le _ _) (hu _)
      exact (add_le_add h₁ (show (if I j = I a then u (I j)*J_func (I j) g else 0) ≤
        u (I j)*J_func (I j) g by
          split
          · exact le_rfl
          · exact mul_nonneg (hu _) (integral_nonneg fun _ => sq_nonneg _))).trans
        (by linarith)
    have hne (j) : i ≠ I j := fun h => hj ⟨j,h.symm⟩
    have hv : J_func i g = mix f (A_op i f) h :=
      test_diag_fixed hh (divided_fixed I hj) _
    simp [hne,hv]
  have hh' := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_add_distrib,sum_add_distrib,test_eq he hh,sum_comm (s:=univ (α:=Fin (n+1)))] at hh'
  simp only [sum_ite_eq',mem_univ,ite_true] at hh'
  rw [inner_A_u_self]
  exact hh'

lemma tuple_loss (hu : ∀ i, 0 ≤ u i) (he : A_u u f = q • f)
    (I : Picks (n+1) p) :
    M_var u * E f (monoSq I) ≤
      ((↑(p+1:ℕ):ℝ))*((M_var u-q)*E f (divided I) +
        ∑ j,u (I j)*ab f (A_op (I j) f) (divided I)) := by
  have ht : ∑ a,E f (fun x => x (I a)*divided I x) = E f (monoSq I) := by
    have hi (a) (_ : a ∈ univ) := ((coord_test (I a)).mul (divided_test I)).ev_int f
    unfold E
    rw [← integral_finsetSum _ hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    simp only [← Finset.sum_mul,show (∑ a,x (I a))*divided I x = monoSq I x from total_weight I hx]
  have h (a : Fin (p+1)) : M_var u * E f (fun x => x (I a)*divided I x) ≤
      (M_var u-q)*E f (divided I) + ∑ j,u (I j)*ab f (A_op (I j) f) (divided I) := by
    have h₁ := tuple_commute hu he I a
    have h₂ := slice_test hu (divided_test I) (I a) f
    dsimp only at h₁ h₂
    linarith
  have hm := sum_le_sum (s:=univ) (fun a _ => h a)
  rw [← Finset.mul_sum,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  exact hm

end
end MaynardTaoAnalytic.Moments
