module

public import FiniteSpectrum
public import MarkedQuotient

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Threshold form and deletion estimates.  Each coordinate has its own
deleted operator.  The common threshold is the maximum of their norms. -/
open Finset ShortFiber

variable {n : ℕ} {a : ℝ}

def form (u : Fin (n+1) → ℝ) (m : ℝ) (x y : L2Simplex (n+1)) :=
  m * ⟪x,y⟫ - ⟪x,A_u u y⟫

lemma form_add {u : Fin (n+1) → ℝ} {m : ℝ} (x y z : L2Simplex (n+1)) :
    form u m (x+y) z = form u m x z + form u m y z := by
  simp only [form, inner_add_left]
  ring

lemma form_symm {u : Fin (n+1) → ℝ} {m : ℝ} (x y : L2Simplex (n+1)) :
    form u m x y = form u m y x := by
  have h : ⟪A_u u x,y⟫ = ⟪x,A_u u y⟫ := A_u_isSymmetric u x y
  rw [form,form,real_inner_comm x y,← h,real_inner_comm (A_u _ _)]

lemma core_sum (u : Fin (n+1) → ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    T_del u i f = ∑ j ∈ univ.erase i,u j • A_op j f := by
  simp only [T_del,A_u,sum_apply]
  rw [← add_sum_erase univ _ (mem_univ i)]
  simp only [zeroAt,ite_true,FunLike.coe_smul,Pi.smul_apply,zero_smul,zero_add]
  exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

lemma weighted_split (u : Fin (n+1) → ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    A_u u f = T_del u i f + u i • A_op i f := by
  rw [core_sum]
  simp only [A_u,sum_apply,smul_apply]
  rw [← add_sum_erase univ _ (mem_univ i),add_comm (u i • A_op i f)]

lemma core_comm (u : Fin (n+1) → ℝ) (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    T_del u i (band i a f) = band i a (T_del u i f) := by
  rw [core_sum,core_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  have hh : Fixed j (fun x : Vec (n+1) => cut a (x i)) :=
    fun _ _ => by simp only [Function.update_of_ne (mem_erase.mp hj).1.symm]
  rw [map_smul]
  exact congrArg (fun x => u j • x) ((band_test i a).comm hh f)

lemma core_nonneg {u : Fin (n+1) → ℝ} (hu : ∀ i, 0 < u i)
    (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    0 ≤ ⟪f,T_del u i f⟫ := by
  rw [core_sum,inner_sum]
  exact sum_nonneg fun j _ => by
    rw [real_inner_smul_right,inner_A_op_self]
    exact mul_nonneg (hu j).le (integral_nonneg fun _ => sq_nonneg _)

variable {u : Fin (n+2) → ℝ}

lemma core_slice (hu : ∀ i, 0 < u i) (i : Fin (n+2)) (f : L2Simplex (n+2)) :
    ⟪f,T_del u i f⟫ ≤ M_var (delWeight u i) * (‖f‖^2 - coordMass f i) := by
  let g := permL2 (delPerm i).symm f
  have h := slicing_loss (u:=delWeight u i) (fun j => (hu (i.succAbove j)).le) g
  have hm : coordMass g (Fin.last (n+1)) = coordMass f i := by
    rw [coordMass_perm]
    simp [delPerm]
  have hn : ‖g‖ = ‖f‖ := permL2_norm _ _
  rw [hm,hn] at h
  rw [core_sum,inner_sum,sum_erase_eq_sub (mem_univ i),
      Fin.sum_univ_succAbove (fun j => ⟪f,u j • A_op j f⟫) i,add_sub_cancel_left]
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_right,inner_A_op_self]
  simp [g,J_func_permL2,delPerm,delWeight]

lemma core_norm_le (hu : ∀ i,0 < u i) (i : Fin (n+2)) :
    ‖T_del u i‖ ≤ B_const u :=
  (T_del_norm (fun j => (hu j).le) i).le.trans (M_var_delWeight_le_B_const u i)

lemma exterior_step (hu : ∀ i,0 < u i) {i : Fin (n+2)} {f : L2Simplex (n+2)}
    (ha : a ≤ 1) (hf : band i a f = 0) :
    ‖T_del u i f‖ ≤ (1-a/2)*B_const u*‖f‖ := by
  have hm := B_const_nonneg u
  have hv := M_var_nonneg (delWeight u i)
  have h : ⟪f,T_del u i f⟫ ≤ (1-a)*M_var (delWeight u i)*‖f‖^2 := by
    linarith only [core_slice hu i f,mul_le_mul_of_nonneg_left (exterior_coord hf) hv]
  have hx := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (M_var_delWeight_le_B_const u i) (sub_nonneg.mpr ha))
    (sq_nonneg _))
  have hpos := symmetric_pos_norm_sq_le (T:=T_del u i)
    (A_u_isSymmetric _) (core_nonneg hu i) (core_norm_le hu i) f
  have hc : 0 ≤ 1-a/2 := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  linarith only [hpos,mul_le_mul_of_nonneg_left hx hm,sq_nonneg (a*B_const u*‖f‖)]

lemma exterior_power (hu : ∀ i,0 < u i) {i : Fin (n+2)} {f : L2Simplex (n+2)}
    (ha : a ≤ 1) (hf : band i a f = 0) (p : ℕ) :
    ‖(T_del u i ^ p) f‖ ≤ ((1-a/2)*B_const u)^p*‖f‖ := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,mul_apply_eq_comp,pow_succ,mul_assoc]
    have hg : band i a (T_del u i f) = 0 := by rw [← core_comm,hf,map_zero]
    exact (ih hg).trans (mul_le_mul_of_nonneg_left (exterior_step hu ha hf)
      (pow_nonneg (mul_nonneg (by linarith) (B_const_nonneg _)) _))

lemma split_power (hu : ∀ i,0 < u i) (i : Fin (n+2)) (f : L2Simplex (n+2))
    {p : ℕ} (hp : 0 < p) (ha : a ≤ 1) :
    ‖(T_del u i ^ p) f‖ ≤ B_const u^p * (‖band i a f‖+(1-a/2)^p*‖f‖) := by
  let T := T_del u i ^ p
  have he : T f = T (band i a f)+T (f-band i a f) := by rw [map_sub,add_sub_cancel]
  have ho : ‖T (band i a f)‖ ≤ B_const u^p*‖band i a f‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((norm_pow_le' _ hp).trans (pow_le_pow_left₀ (norm_nonneg _) (core_norm_le hu i) _))
      (norm_nonneg _))
  rw [show (T_del u i ^ p) f = _ from he]
  refine (norm_add_le _ _).trans (add_le_add ho
    (exterior_power hu ha (band_exterior i a f) _)) |>.trans ?_
  rw [mul_pow, mul_add]
  have hm := B_const_nonneg u
  have hx : 0 ≤ 1-a/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left (exterior_norm i a f)
    (show 0 ≤ (1-a/2)^p * B_const u^p by positivity)]

end
end XorOpenProblems.Weighted
