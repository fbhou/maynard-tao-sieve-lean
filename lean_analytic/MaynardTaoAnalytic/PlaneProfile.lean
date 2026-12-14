module

public import MaynardTaoAnalytic.CornerAlgebra

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The planar top marginal supplies the fixed direction used on
every subinterval in the three-dimensional argument. -/
open Relative Gap Set

def plane := Mk_val 2 - 1

lemma plane_range : 1/3 ≤ plane ∧ plane ≤ 1/2 := by
  have h := classical_A2_complete_spectrum
  let w := 1-1/Mk_val 2
  have hm : 1 < Mk_val 2 := h.2.2.1
  have hw : w * exp w = exp (-1) := h.2.2.2.2.2.2.2.2
  have hv : 1/4 ≤ w := by
    by_contra! hv
    have he : exp (1+w) < 4 := by
      have h₁ : 1+w < log 2+log 2 := by linarith [Real.log_two_gt_d9]
      have h₂ := exp_lt_exp.mpr h₁
      rw [exp_add (log 2),exp_log (by norm_num : (0:ℝ) < 2)] at h₂
      linarith
    have h₃ : w * exp (1+w) = 1 := by
      rw [add_comm,exp_add,← mul_assoc,hw,← exp_add,neg_add_cancel,exp_zero]
    nlinarith [exp_pos (1+w)]
  have hq : Mk_val 2 - Mk_val 1 < 1/(↑(0+2:ℕ):ℝ) := (Mk_increment_lt_inv 0).2
  rw [Mk_val_one] at hq
  norm_num at hq
  have hl : 1/Mk_val 2 ≤ 3/4 := by unfold w at hv;linarith
  rw [div_le_iff₀ (by linarith)] at hl
  unfold plane;constructor <;> linarith

structure Profile (a : ℝ) (ψ : ℝ → ℝ) : Prop extends BFn ψ where
  nonneg : ∀ x,0 ≤ ψ x
  norm : ψ 0 = 1
  equation : ∀ x ∈ I,(a+x)*ψ x = ∫ y in Icc (0:ℝ) (1-x),ψ y

def planeRow (F : Vec 2 → ℝ) (x : ℝ) := marginal F (fun _ => x)
def planePoint (x y : ℝ) : Vec 2 :=
  (Fin.last 1).insertNth y (fun _ => x)

lemma plane_mem {x y : ℝ} (hx : x ∈ I) (hy : y ∈ Icc 0 (1-x)) :
    planePoint x y ∈ simplex 2 := by
  rw [planePoint,mem_simplex_insertNth]
  exact ⟨⟨fun _ => hx.1,by simpa using hx.2⟩,hy.1,by simpa using hy.2⟩

lemma planes_exist : ∃ (F : Vec 2 → ℝ), Symmetric F ∧ (∀ x,0 ≤ F x) ∧
    0 < F (planePoint 0 0) ∧
    ∀ x ∈ I,∀ y ∈ Icc 0 (1-x),
      planeRow F x + planeRow F y = Mk_val 2 * F (planePoint x y) := by
  obtain ⟨g,hg,he,_,hne,hE⟩ := maximizer_continuous_pos_lipschitz 1 (units 2) (units_pos _)
  have h₀ : 0 ≤ᵐ[μSimplex 2] (toL2 g : Vec 2 → ℝ) := by
    filter_upwards [toL2_ae_eq g,ae_restrict_mem (simplex_measurableSet _)] with x hx hm
    rw [hx,extSimplex_of_mem g hm];exact (hg _).le
  have hF := sym_C (g:=g) (fun σ =>
    maximizer_perm_invariant (units_pos _) (σ:=σ) rfl hne h₀ hE)
  have h₁ : planePoint 0 0 ∈ simplex 2 := plane_mem ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,by norm_num⟩
  refine ⟨_,hF,?_,by rw [extSimplex_of_mem _ h₁];exact hg _,?_⟩
  · intro x;by_cases h : x ∈ simplex 2
    · rw [extSimplex_of_mem _ h];exact (hg _).le
    rw [extSimplex_of_notMem _ h]
  intro x hx y hy
  have hs := plane_mem hx hy
  have h := congrArg (fun q : CSimplex 2 => q ⟨planePoint x y,hs⟩) he
  simp only [A_u_C,units,sum_apply,one_smul,A_C_op_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
    ← hF.toFit.trial.raw] at h
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_one] at h
  unfold planePoint at h
  rw [hF.other_line,line_last,show Function.update (fun _ : Fin 1 => x) 0 y =
    (fun _ => y) by ext i;rw [Subsingleton.elim i 0,Function.update_self]] at h
  rw [extSimplex_of_mem _ hs,add_comm]
  exact h

lemma planeRow_int {F : Vec 2 → ℝ} (hf : Fit 1 F) (x : ℝ) :
    planeRow F x = ∫ y in Icc (0:ℝ) (1-x),F (planePoint x y) := by
  apply zero_extend_int measurableSet_Icc
  intro y hy
  by_contra h
  have hs := (mem_simplex_insertNth (Fin.last 1) y (fun _ => x)).mp (hf.supp _ h)
  exact hy ⟨hs.2.1,by simpa using hs.2.2⟩

theorem plane_profile : ∃ ψ,Profile plane ψ := by
  obtain ⟨F,hF,hp,hv,he⟩ := planes_exist
  have ht : 0 < Mk_val 2 := by have hh := plane_range.1;unfold plane at hh;linarith
  have hz : 0 < planeRow F 0 := by
    have h := he 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,by norm_num⟩
    linarith [mul_pos ht hv]
  let c := (planeRow F 0)⁻¹
  have hr : BFn (planeRow F) := hF.toFit.marg.toBFn.comp
    (u:=fun t => fun _ : Fin 1 => t) (by fun_prop)
  refine ⟨_,⟨(BFn.const c).mul hr,fun t =>
    mul_nonneg (inv_pos.mpr hz).le (integral_nonneg fun _ => hp _),
    inv_mul_cancel₀ hz.ne',?_⟩⟩
  intro x hx
  have hu : (∫ y in Icc (0:ℝ) (1-x),planeRow F x + planeRow F y) =
      Mk_val 2 * planeRow F x := by
    rw [planeRow_int hF.toFit x,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [← planeRow_int hF.toFit x];exact he x hx y hy
  rw [integral_add (integrableOn_const isCompact_Icc.measure_lt_top.ne) (hr.intervalInt _ _),
    setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal
    (sub_nonneg.mpr hx.2)] at hu
  rw [integral_const_mul]
  unfold plane
  linear_combination -c * hu

end
end MaynardTaoAnalytic.Low

