module

public import MaynardTaoAnalytic.TailCompare

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dual testing in the last coordinate. The reference vector is the
actual top vector at weight one. A multiplier changes only its sections. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {w v : ℝ → ℝ} {T m b L : ℝ}
  {f : L2Simplex (n+1)}

lemma nice_add (hw : Nice w) (hv : Nice v) : Nice (fun t => w t + v t) :=
  ⟨hw.meas.add hv.meas,hw.cont.add hv.cont⟩

lemma form_add (f g : L2Simplex (n+1)) (hw : Nice w) (hv : Nice v) :
    form (fun t => w t+v t) f g = form w f g + form v f g := by
  simp only [form,add_mul,integral_add (hw.int f g) (hv.int f g)]

lemma section_control (ha : ∀ i,0 ≤ a i) (hm : m = M_var_any a) (ht : m < T)
    (he : A_u (Fin.snoc a 1) f = T • f)
    (hw : Nice w) (hw0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t)
    (hv : Nice v) (hv0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t) :
    form w f f + form v f (A_op (Fin.last n) f) ≤
      (∫ t in Icc (0:ℝ) 1, (w t / denom T m t + v t) / denom T m t) * J_func (Fin.last n) f := by
  have hm0 : 0 ≤ m := hm.symm ▸ M_var_any_nonneg a
  have hp := hw.over hm0 ht
  have hp0 : ∀ t ∈ Icc (0:ℝ) 1,0 ≤ w t / denom T m t :=
    fun t h => div_nonneg (hw0 t h) (den_pos hm0 ht h).le
  have hu := nice_add hp hv
  have hu0 := fun t (h : t ∈ Icc (0:ℝ) 1) => add_nonneg (hp0 t h) (hv0 t h)
  have h₁ := section_lower ha hm he hp hp0
  rw [form_congr _ _ (v:=w) (fun t h => div_mul_cancel₀ _ (den_pos hm0 ht h).ne')] at h₁
  have h₂ := section_upper ha hm ht he hu hu0
  rw [form_add _ _ hp hv] at h₂
  refine (add_le_add_left h₁ _).trans (h₂.trans ?_)
  exact section_diag _ _ (hu.over hm0 ht) (fun t h => div_nonneg (hu0 t h) (den_pos hm0 ht h).le)

lemma dual_square (i : Fin (n+1)) (hb : 0 < b) (f g : L2Simplex (n+1)) :
    2 * ⟪g,A_op i f⟫ - b * J_func i g ≤ J_func i f / b := by
  have h : 0 ≤ ⟪f-b • g,A_op i (f-b • g)⟫ := by
    rw [inner_A_op_self]; exact integral_nonneg fun _ => sq_nonneg _
  have hc : ⟪f,A_op i g⟫ = ⟪g,A_op i f⟫ := by
    rw [real_inner_comm]; exact A_op_isSymmetric _ _ _
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_right,real_inner_smul_left,
    inner_sub_right,inner_smul_right,hc,inner_A_op_self,inner_A_op_self] at h
  rw [le_div_iff₀ hb];linarith

lemma dual_test (he : A_u (Fin.snoc a 1) f = T • f) (hb : 0 < b)
    (hl : M_var (Fin.snoc a b) ≤ L) (hw : Nice w) :
    J_func (Fin.last n) f + (T-L)*form (fun t => w t ^ 2) f f -
      form (fun t => (w t-1)^2) f (A_op (Fin.last n) f) ≤ J_func (Fin.last n) f / b := by
  let i := Fin.last n
  have h₁ := dual_square i hb f (hw.act f)
  rw [hw.pair] at h₁
  have h₂ := (inner_A_u_le_M_var (Fin.snoc a b) (hw.act f)).trans
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  rw [inner_A_u_self,Fin.sum_univ_castSucc,hw.norm] at h₂
  simp only [Fin.snoc_castSucc,Fin.snoc_last] at h₂
  have h₃ := core_identity he hw
  rw [hw.norm] at h₃
  have hh : (fun t => (w t-1)^2) = fun t => (w t^2-2*w t)+1 := by ext;ring
  rw [hh,form_add _ _ (hw.sq.sub ((nice_const 2).mul hw)) (nice_const 1),
    form_sub _ _ hw.sq ((nice_const 2).mul hw),form_scale,form_one,inner_A_op_self]
  unfold i at h₁
  linarith

lemma dual_loss (ha : ∀ i,0 ≤ a i) (hm : m = M_var_any a) (ht : m < T)
    (he : A_u (Fin.snoc a 1) f = T • f) (hf : ‖f‖ = 1) (hb : 0 < b)
    (hl : M_var (Fin.snoc a b) ≤ L) (hlt : L ≤ T)
    (hw : Nice w) {C : ℝ} (hC : ∀ t ∈ Icc (0:ℝ) 1,w t ^ 2 ≤ C) :
    J_func (Fin.last n) f + (T-L)*C -
      (∫ t in Icc (0:ℝ) 1,
         ((T-L)*(C-w t^2) / denom T m t + (w t-1)^2) / denom T m t) * J_func (Fin.last n) f ≤
      J_func (Fin.last n) f / b := by
  have hz := section_control ha hm ht he ((nice_const (T-L)).mul ((nice_const C).sub hw.sq))
    (fun t h => mul_nonneg (sub_nonneg.mpr hlt) (sub_nonneg.mpr (hC t h)))
    (hw.sub (nice_const 1)).sq (fun _ _ => sq_nonneg _)
  have heq : form (fun _ => C) f f = C := by
    simpa only [mul_one,form_one,real_inner_self_eq_norm_sq,hf,one_pow] using
      (form_scale (w:=fun _ => 1) f f C)
  rw [form_scale,form_sub _ _ (nice_const C) hw.sq,heq] at hz
  linarith [dual_test he hb hl hw]

end
end MaynardTaoAnalytic.Append

