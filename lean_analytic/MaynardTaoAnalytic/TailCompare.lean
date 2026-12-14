module

public import MaynardTaoAnalytic.TailForms

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Comparison with a scalar linear denominator in every last-coordinate
section. The estimates hold against all nonnegative continuous tests. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {w : ℝ → ℝ} {T m : ℝ}
  {f : L2Simplex (n+1)}

lemma core_identity (he : A_u (Fin.snoc a 1) f = T • f) (hw : Nice w) :
    (∑ i, a i * J_func i.castSucc (hw.act f)) +
      form (fun t => w t ^ 2) f (A_op (Fin.last n) f) = T * ‖hw.act f‖^2 := by
  have hp : ⟪hw.act f,hw.act (A_u (Fin.snoc a 1) f)⟫ = T * ‖hw.act f‖^2 := by
    rw [he,hw.pair₂]
    rw [hw.norm,← form_scale]
    unfold form
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul T f] with x hx
    simp only [hx,Pi.smul_apply,smul_eq_mul];ring
  rw [← hp]
  have hh : ∀ g : L2Simplex (n+1), ⟪hw.act f,hw.act g⟫ = ⟪hw.sq.act f,g⟫ :=
    fun g => by rw [hw.pair₂,hw.sq.pair]
  rw [hh]
  simp only [A_u,sum_apply,smul_apply,inner_sum,inner_smul_right]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,one_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← hh,← hw.comm,inner_A_op_self]
  · rw [hw.sq.pair]

lemma section_lower (ha : ∀ i,0 ≤ a i) (hm : m = M_var_any a)
    (he : A_u (Fin.snoc a 1) f = T • f) (hw : Nice w)
    (hw0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) :
    form (fun t => w t * denom T m t) f f ≤ form w f (A_op (Fin.last n) f) := by
  have hc := core_identity he hw.sqrt
  have hn := slicing_loss ha (hw.sqrt.act f)
  rw [← hm] at hn
  have hd : EqOn (fun t => (√(w t))^2) w (Icc 0 1) :=
    fun t ht => Real.sq_sqrt (hw0 t ht)
  rw [form_congr _ _ hd] at hc
  have hs : form (fun t => w t * denom T m t) f f =
      (T-m)*‖hw.sqrt.act f‖^2 + m * coordMass (hw.sqrt.act f) (Fin.last n) := by
    rw [← real_inner_self_eq_norm_sq,← axis_form,← real_inner_smul_left,
      ← real_inner_smul_left,← inner_add_left,L2.inner_def,form]
    apply integral_congr_ae
    let g := hw.sqrt.act f
    filter_upwards [Lp.coeFn_add ((T-m) • g) (m • axis (Fin.last n) g),
      Lp.coeFn_smul (T-m) g,Lp.coeFn_smul m (axis (Fin.last n) g),
      axis_ae (Fin.last n) g,hw.sqrt.ae f,ae_restrict_mem (simplex_measurableSet _)]
      with x hx h₁ h₂ h₃ h₄ h₅
    simp only [g] at *
    simp only [Real.inner_apply,hx,Pi.add_apply,h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄,denom]
    linear_combination -((T-(1-x (Fin.last n))*m) * (f x)^2) *
      (Real.sq_sqrt (hw0 _ (simplex_subset_unitCube _ h₅ (Fin.last n) trivial)))
  rw [hs];linarith

lemma section_upper (ha : ∀ i,0 ≤ a i) (hm : m = M_var_any a) (ht : m < T)
    (he : A_u (Fin.snoc a 1) f = T • f) (hw : Nice w)
    (hw0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) :
    form w f (A_op (Fin.last n) f) ≤
      form (fun t => w t / denom T m t) (A_op (Fin.last n) f) (A_op (Fin.last n) f) := by
  let g := A_op (Fin.last n) f
  have hm0 : 0 ≤ m := hm.symm ▸ M_var_any_nonneg a
  have h₁ := hw.mul (nice_den T m)
  have h₂ := hw.over hm0 ht
  have hz : 2 * form w f g ≤ form (fun t => w t * denom T m t) f f +
      form (fun t => w t / denom T m t) g g := by
    unfold form
    rw [← integral_const_mul,← integral_add (h₁.int f f) (h₂.int g g)]
    refine integral_mono_ae ((hw.int f g).const_mul _) ((h₁.int f f).add (h₂.int g g)) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    have hi := simplex_subset_unitCube _ hx (Fin.last n) trivial
    have hp := den_pos hm0 ht hi
    field_simp
    nlinarith only [mul_nonneg (hw0 _ hi) (sq_nonneg (denom T m (x (Fin.last n)) * f x-g x))]
  unfold g at hz
  linarith [section_lower ha hm he hw hw0]

lemma section_diag (i : Fin (n+1)) (f : L2Simplex (n+1)) (hw : Nice w)
    (hw0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) :
    (∫ x, w (x i) * (A_op i f x * A_op i f x) ∂μSimplex (n+1)) ≤
       (∫ t in Icc 0 1, w t) * J_func i f := by
  let j := (Icc (0:ℝ) 1).indicator w
  let r := fun x : Vec (n+1) => j (x i) * A_raw i f x ^ 2
  have hj : Integrable j := (integrable_indicator_iff measurableSet_Icc).mpr hw.cont.integrableOn_Icc
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have he : r ∘ e.symm = fun p => j p.1 * T_op i f p.2 ^ 2 := by
    ext p
    change r (i.insertNth p.1 p.2) = _
    simp only [r,A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  have hr : Integrable r := by
    apply (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp
    rw [he,Measure.volume_eq_prod]
    exact hj.mul_prod (T_op_sq_integrable i f)
  calc
    _ = ∫ x, r x ∂μSimplex (n+1) := by
      apply integral_congr_ae
      filter_upwards [A_op_ae_eq i f,ae_restrict_mem (simplex_measurableSet _)] with x hx hm
      rw [hx]
      simp only [r,j,indicator_of_mem (simplex_subset_unitCube _ hm i trivial),sq]
    _ ≤ ∫ x, r x := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x =>
      mul_nonneg (indicator_nonneg hw0 _) (sq_nonneg _)) hr
    _ = _ := by
      rw [← hmp.integral_comp' (g:=r)]
      change ∫ x, (r ∘ e.symm) x = _
      rw [he,Measure.volume_eq_prod,
        integral_prod_mul j (fun y => T_op i f y ^ 2)]
      simp only [j,integral_indicator measurableSet_Icc,J_func]

end
end MaynardTaoAnalytic.Append

