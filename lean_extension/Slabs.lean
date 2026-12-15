module

public import FinitePower
public import MaynardTaoAnalytic.ShortFiberDual

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A slab close to a coordinate face and its complement. -/
open ShortFiber Finset
variable {n : ℕ} {a : ℝ}

def band (i : Fin (n+1)) (a : ℝ) := short i a

lemma band_test (i : Fin (n+1)) (a : ℝ) :
    Test (fun x : Vec (n+1) => cut a (x i)) := by
  refine ⟨(cut_meas a).comp (measurable_pi_apply i),fun _ _ => ?_⟩
  unfold cut
  split <;> norm_num

lemma band_symm (i : Fin (n+1)) (a : ℝ) (f g : L2Simplex (n+1)) :
    ⟪band i a f,g⟫ = ⟪f,band i a g⟫ :=
  (band_test i a).symm f g

lemma band_ae (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    (band i a f : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] fun x => cut a (x i)*f x :=
  short_ae i a f

lemma band_idem (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    band i a (band i a f) = band i a f := by
  apply Lp.ext
  filter_upwards [band_ae i a (band i a f),band_ae i a f] with x h₁ h₂
  rw [h₁,h₂]
  unfold cut
  split <;> ring

lemma band_exterior (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    band i a (f - band i a f) = 0 := by
  rw [map_sub,band_idem,sub_self]

lemma orthogonal_pair {i : Fin (n+1)} {f g : L2Simplex (n+1)}
    (hf : band i a f = f) (hg : band i a g = 0) : ⟪f,g⟫ = 0 := by
  rw [← hf,band_symm,hg,inner_zero_right]

lemma exterior_norm (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    ‖f-band i a f‖ ≤ ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h : ⟪band i a f, f-band i a f⟫ = 0 :=
    orthogonal_pair (band_idem i a f) (band_exterior i a f)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm f] at h
  rw [norm_sub_sq_real]
  linarith [sq_nonneg ‖band i a f‖]

lemma band_abs (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    ‖band i a (absL2 f)‖ = ‖band i a f‖ := by
  suffices h : band i a (absL2 f) = absL2 (band i a f) by rw [h,absL2_norm]
  apply Lp.ext
  filter_upwards [band_ae i a (absL2 f),absL2_ae_eq f,
    absL2_ae_eq (band i a f),band_ae i a f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  unfold cut
  split <;> simp

lemma core_sum (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    T_del (units _) i f = ∑ j ∈ univ.erase i,A_op j f := by
  simp only [T_del,A_u,sum_apply]
  rw [← add_sum_erase univ _ (mem_univ i)]
  simp only [zeroAt,ite_true,FunLike.coe_smul,Pi.smul_apply,zero_smul,zero_add]
  exact sum_congr rfl fun j hj => by
    rw [ite_eq_right (mem_erase.mp hj).1,units,one_smul]

lemma unit_split (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    A_u (units (n+1)) f = T_del (units _) i f + A_op i f := by
  rw [core_sum]
  simp only [A_u,units,sum_apply,one_smul]
  rw [← add_sum_erase univ _ (mem_univ i),add_comm (A_op i f)]

lemma core_comm (i : Fin (n+1)) (a : ℝ) (f : L2Simplex (n+1)) :
    T_del (units _) i (band i a f) = band i a (T_del (units _) i f) := by
  rw [core_sum,core_sum,map_sum]
  apply sum_congr rfl
  intro j hj
  have hh : Fixed j (fun x : Vec (n+1) => cut a (x i)) :=
    fun _ _ => by simp only [Function.update_of_ne (mem_erase.mp hj).1.symm]
  exact (band_test i a).comm hh f

lemma exterior_coord {i : Fin (n+1)} {f : L2Simplex (n+1)} (h : band i a f = 0) :
    a*‖f‖^2 ≤ coordMass f i := by
  rw [← axis_form,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _) (L2.integrable_inner _ _) ?_
  have he := band_ae i a f
  rw [h] at he
  filter_upwards [he,Lp.coeFn_zero ℝ 2 (μSimplex (n+1)),axis_ae i f] with x hx h₀ hx'
  rw [h₀] at hx
  simp only [Real.inner_apply,hx']
  rcases le_or_gt (x i) a with hle|hlt
  · simp [cut,hle] at hx
    simp [← hx]
  linarith only [mul_le_mul_of_nonneg_right hlt.le (sq_nonneg (f x))]

lemma core_norm (i : Fin (n+2)) :
    ‖T_del (units _) i‖ = Mk_val (n+1) := by
  exact T_del_norm (u:=units (n+2)) (fun _ => zero_le_one) i

lemma core_nonneg (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    0 ≤ ⟪f,T_del (units _) i f⟫ := by
  rw [core_sum,inner_sum]
  exact sum_nonneg fun j _ => by
    rw [inner_A_op_self]
    exact integral_nonneg fun _ => sq_nonneg _

lemma exterior_step {i : Fin (n+2)} {f : L2Simplex (n+2)}
    (ha : a ≤ 1) (hf : band i a f = 0) :
    ‖T_del (units _) i f‖ ≤ (1-a/2)*Mk_val (n+1)*‖f‖ := by
  have hm := Mk_val_nonneg (n+1)
  have h := omit_slice (n:=n+1) rfl (Mk_val (n+1)) i f
  rw [omitForm,unit_split i,inner_add_right,add_sub_cancel_right,real_inner_self_eq_norm_sq] at h
  have hu : ⟪f,T_del (units _) i f⟫ ≤ (1-a)*Mk_val (n+1)*‖f‖^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left (exterior_coord hf) hm]
  have hpos := symmetric_pos_norm_sq_le (T:=T_del (units _) i)
    (A_u_isSymmetric _) (core_nonneg i) (core_norm i).le f
  have hc : 0 ≤ 1-a/2 := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  linarith only [hpos,mul_le_mul_of_nonneg_left hu hm,
      sq_nonneg (a*Mk_val (n+1)*‖f‖)]

lemma exterior_power {i : Fin (n+2)} {f : L2Simplex (n+2)}
    (ha : a ≤ 1) (hf : band i a f = 0) (p : ℕ) :
    ‖(T_del (units _) i ^ p) f‖ ≤ ((1-a/2)*Mk_val (n+1))^p*‖f‖ := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,mul_apply_eq_comp,pow_succ,mul_assoc]
    have hg : band i a (T_del (units _) i f) = 0 := by rw [← core_comm,hf,map_zero]
    exact (ih hg).trans (mul_le_mul_of_nonneg_left (exterior_step ha hf)
      (pow_nonneg (mul_nonneg (by linarith) (Mk_val_nonneg _)) _))

lemma core_power (i : Fin (n+2)) (f : L2Simplex (n+2)) {p : ℕ} (hp : 0 < p) :
    ‖(T_del (units _) i ^ p) f‖ ≤ (Mk_val (n+1))^p*‖f‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_pow_le' _ hp).trans_eq (by rw [core_norm])

lemma split_power (i : Fin (n+2)) (f : L2Simplex (n+2)) {p : ℕ} (hp : 0 < p)
    (ha : a ≤ 1) :
    ‖(T_del (units _) i ^ p) f‖ ≤ Mk_val (n+1)^p *
       (‖band i a f‖+(1-a/2)^p*‖f‖) := by
  let T := T_del (units _) i ^ p
  have he : T f = T (band i a f)+T (f-band i a f) := by rw [map_sub,add_sub_cancel]
  rw [show (T_del (units _) i ^ p) f = _ from he]
  refine (norm_add_le _ _).trans (add_le_add (core_power i _ hp)
    (exterior_power ha (band_exterior i a f) _)) |>.trans ?_
  rw [mul_pow, mul_add]
  have hm := Mk_val_nonneg (n+1)
  have hx : 0 ≤ 1-a/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left (exterior_norm i a f)
    (show 0 ≤ (1-a/2)^p * Mk_val (n+1)^p by positivity)]


lemma norm_line (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    J_func i f ≤ ‖f‖^2 := by
  rw [← inner_A_op_self]
  have h := ((A_op i).le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (A_op_norm_le_one i) (norm_nonneg _))
  rw [one_mul] at h
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (sq _).symm))

lemma band_line_sq (i : Fin (n+1)) (f : L2Simplex (n+1)) (ha : 0 ≤ a) :
    ‖band i a (A_op i f)‖^2 ≤ a*J_func i f := by
  let g := band i a (A_op i f)
  let R := fun x : Vec (n+1) => (onSimplex _ (fun y => cut a (y i)*A_raw i f y) x)^2
  have hR : (fun x => onSimplex _ g x ^2) =ᵐ[volume] R := by
    have he := (ae_restrict_iff' (simplex_measurableSet _)).mp (band_ae i a (A_op i f))
    have hf := (ae_restrict_iff' (simplex_measurableSet _)).mp (A_op_ae_eq i f)
    filter_upwards [he,hf] with x hx hy
    by_cases hm : x ∈ simplex (n+1)
    · dsimp only [R,onSimplex,g]
      rw [indicator_of_mem hm,indicator_of_mem hm,hx hm,hy hm]
    simp [R,onSimplex,hm]
  have hI := (L2Simplex.integrable_sq_onSimplex g).congr hR
  have hJ := slice_integrable i hI
  rw [← L2Simplex.I_func_eq_norm_sq,I_func,integral_congr_ae hR,slice_integral i hI,
      integral_integral_swap hJ,J_func,← integral_const_mul]
  refine integral_mono_ae hJ.integral_prod_right ((T_op_sq_integrable i f).const_mul _) ?_
  filter_upwards [hJ.prod_left_ae] with y hy
  let F := (Icc (0:ℝ) a).indicator (fun _ => T_op i f y ^2)
  have hF : Integrable F volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hE : (∫ t,F t) = a*T_op i f y^2 := by
    unfold F
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,Measure.real,
      Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ha]
  refine (integral_mono hy hF ?_).trans_eq hE
  intro t
  change R (i.insertNth t y) ≤ F t
  by_cases hh : i.insertNth t y ∈ simplex (n+1)
  · have ht := ((mem_simplex_insertNth _ _ _).mp hh).2.1
    unfold R F
    rw [onSimplex,indicator_of_mem hh]
    by_cases hta : t ≤ a
    · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) a from ⟨ht,hta⟩)]
      simp only [Fin.insertNth_apply_same,cut,ite_eq_left hta,one_mul,A_raw,
        Fin.insertNth_apply_succAbove,le_refl]
    rw [indicator_of_notMem (show t ∉ Icc (0:ℝ) a from fun h => hta h.2)]
    simp [cut,hta]
  unfold R
  rw [onSimplex,indicator_of_notMem hh]
  unfold F
  by_cases ht : t ∈ Icc (0:ℝ) a
  · rw [indicator_of_mem ht,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  simp [ht]

lemma band_line (i : Fin (n+1)) (f : L2Simplex (n+1)) (ha : 0 ≤ a) :
    ‖band i a (A_op i f)‖ ≤ √a * ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt ha]
  exact (band_line_sq i f ha).trans (mul_le_mul_of_nonneg_left (norm_line i f) ha)

end
end XorOpenProblems.Count

