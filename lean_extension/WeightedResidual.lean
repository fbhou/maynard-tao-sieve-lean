module

public import WeightedCore

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A weighted lift at its own deletion norm has a vanishing
residual on the marked face. No equality of the deletion norms is used. -/
open Finset
variable {n : ℕ} {a m : ℝ} {p : ℝ → ℝ}

def frozen (u : Fin (n+1) → ℝ) (m : ℝ) (i : Fin (n+1)) (v : CSimplex n) :=
  m • node i v - ∑ j ∈ univ.erase i,u j • A_C_op j (node i v)
def hold (u : Fin (n+1) → ℝ) (m : ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) :=
  m • f - T_del u i f
def diffOp (u : Fin (n+1) → ℝ) (m : ℝ) (f : L2Simplex (n+1)) :=
  m • f - A_u u f

lemma diff_pair {u : Fin (n+1) → ℝ} (f g : L2Simplex (n+1)) :
    ⟪f,diffOp u m g⟫ = form u m f g := by
  rw [diffOp,inner_sub_right,real_inner_smul_right,form]

lemma diff_split (u : Fin (n+1) → ℝ) (m : ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    diffOp u m f = hold u m i f - u i • A_op i f := by
  rw [diffOp,hold,weighted_split u i,sub_add_eq_sub_sub]

lemma smooth_frozen (u : Fin (n+1) → ℝ) (m : ℝ) (i : Fin (n+1))
    {v : CSimplex n} (h : Smooth v) : Smooth (frozen u m i v) :=
  ((h.node i).smul _).sub (smooth_sum _ _ (fun j => ((h.node i).axis j).smul _))

lemma frozen_zero {u : Fin (n+2) → ℝ} (i : Fin (n+2)) {v : CSimplex (n+1)}
    (he : A_u_C (delWeight u i) v = m • v)
    (x : simplex (n+2)) : frozen u m i v (Face.atZero i x) = 0 := by
  let y := eraseMap i x
  let z := Face.atZero i x
  have hz : z.1 = i.insertNth 0 y.1 := (Fin.insertNth_removeNth i 0 x.1).symm
  have hn : node i v z = v y := by
    have h := insert_zero i v y.1
    rw [←hz,extSimplex_of_mem _ z.2,extSimplex_of_mem _ y.2] at h
    exact h
  have hf : ∑ j,delWeight u i j * A_C_op j v y = m*v y := by
    have h := congrArg (fun w : CSimplex (n+1) => w y) he
    simpa only [A_u_C,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,
      smul_eq_mul] using h
  have hr : (∑ j ∈ univ.erase i,u j*A_C_op j (node i v) z) =
      ∑ j,delWeight u i j * A_C_op j v y := by
    rw [sum_erase_eq_sub (mem_univ _),Fin.sum_univ_succAbove
        (fun j => u j*A_C_op j (node i v) z) i,add_sub_cancel_left]
    exact sum_congr rfl (fun j _ => congrArg (u (i.succAbove j) * ·) (node_trace i v j y z hz))
  change m*node i v z - (∑ j ∈ univ.erase i,u j • A_C_op j (node i v)) z = 0
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,hr,hf,hn,sub_self]

lemma frozen_bound {u : Fin (n+2) → ℝ} (i : Fin (n+2)) {v : CSimplex (n+1)} (hv : Smooth v)
    (he : A_u_C (delWeight u i) v = m • v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : simplex (n+2), |frozen u m i v x| ≤ L*x.1 i := by
  obtain ⟨L,hL,h⟩ := smooth_frozen u m i hv
  refine ⟨L,hL,fun x => ?_⟩
  have hx := h x (Face.atZero i x)
  have hdist : l1Dist x.1 (Face.atZero i x).1 = x.1 i := by
    change (∑ j, |x.1 j-Function.update x.1 i 0 j|) = _
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [hj])]
    rw [Function.update_self,sub_zero,abs_of_nonneg (x.2.1 i)]
  rwa [frozen_zero i he,sub_zero,hdist] at hx


lemma hold_ae (u : Fin (n+1) → ℝ) (m : ℝ) (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) :
    (hold u m i (wave i v hp) : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)]
      fun x => p (x i)*extSimplex (frozen u m i v) x := by
  let w := wave i v hp
  let f := fun j => u j • A_op j w
  have hz : ∀ᵐ x ∂ μSimplex (n+1), ∀ j ∈ univ.erase i,
     (f j : Vec (n+1) → ℝ) x = p (x i)*(u j*extSimplex (A_C_op j (node i v)) x) := by
    apply (ae_ball_iff (univ.erase i).countable_toSet).mpr
    intro j hj
    filter_upwards [wave_axis (mem_erase.mp hj).1 v hp,Lp.coeFn_smul (u j) (A_op j w)]
      with x hx hs
    change ((u j • A_op j w : L2Simplex (n+1)) : Vec (n+1) → ℝ) x = _
    rw [hs,Pi.smul_apply,smul_eq_mul,show A_op j w x = _ from hx]
    ring
  unfold hold
  rw [core_sum]
  filter_upwards [Lp.coeFn_sub (m • w) (∑ j ∈ univ.erase i,f j),
    Lp.coeFn_smul m w,wave_ae i v hp,sum_L2_ae_eq (univ.erase i) f,
    hz,ae_restrict_mem (simplex_measurableSet _)] with x hx hy hw hq ht hm
  change ((m • w-(∑ j ∈ univ.erase i,f j) : L2Simplex (n+1)) : Vec (n+1) → ℝ) x = _
  rw [hx,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul,hq,sum_congr rfl ht,←mul_sum,
      show w x = atom i v p x from hw,atom,extSimplex_of_mem _ hm,extSimplex_of_mem _ hm]
  simp only [frozen,sub_apply,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,
             Pi.smul_apply,smul_eq_mul,extSimplex_of_mem _ hm]
  ring

lemma hold_sq {u : Fin (n+2) → ℝ} (i : Fin (n+2)) (v : CSimplex (n+1))
    {L : ℝ} (h : ∀ x : simplex (n+2), |frozen u m i v x| ≤ L*x.1 i)
    (hp : Local a p) :
    ‖hold u m i (wave i v hp.toBFn)‖^2 ≤ L^2 * vol (n+1) * a * bill a p := by
  let g := hold u m i (wave i v hp.toBFn)
  let b := fun x : Vec (n+2) => p (x i)*extSimplex (frozen u m i v) x
  have hba : onSimplex _ g =ᵐ[volume] b := by
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp
      (hold_ae u m i v hp.toBFn)] with x hx
    by_cases hm : x ∈ simplex (n+2)
    · rw [onSimplex,indicator_of_mem hm]
      exact hx hm
    simp [onSimplex,b,hm,extSimplex_of_notMem _ hm]
  have hi := (L2Simplex.integrable_sq_onSimplex g).congr (hba.pow_const 2)
  have hj : Integrable (fun x => b x^2) volume := hi
  change ‖g‖^2 ≤ _
  have hv : (∫ x,onSimplex (n+2) g x^2) = ∫ x,b x^2 := integral_congr_ae (hba.pow_const 2)
  rw [← L2Simplex.I_func_eq_norm_sq,I_func,hv]
  rw [slice_integral i hj]
  have hout (t : ℝ) (ht : t ∉ Icc 0 a) :
      (∫ y, b (i.insertNth t y)^2)=0 := by simp [b,hp.off ht]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,bill,← integral_const_mul]
  refine setIntegral_mono_on (slice_integrable i hj).integral_prod_left.integrableOn
    ((bill_int hp.toBFn a).const_mul _) measurableSet_Icc ?_
  intro t ht
  have ho (y : Vec (n+1)) (hy : y ∉ simplex (n+1)) : b (i.insertNth t y)^2=0 := by
    have hz : i.insertNth t y ∉ simplex (n+2) :=
      fun h => hy ((mem_simplex_insertNth _ _ _).mp h).1
    simp [b,extSimplex_of_notMem _ hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  have hl : ∀ y ∈ simplex (n+1),‖b (i.insertNth t y)^2‖ ≤ p t^2 * (L*t)^2 := by
    intro y _
    unfold b
    rw [Fin.insertNth_apply_same,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases hm : i.insertNth t y ∈ simplex (n+2)
    · rw [extSimplex_of_mem _ hm]
      have hk := h ⟨_,hm⟩
      simp only [Fin.insertNth_apply_same] at hk
      exact sq_le_sq.mpr (hk.trans (le_abs_self _))
    rw [extSimplex_of_notMem _ hm,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (volume_simplex_lt_top _) hl).trans ?_
  change p t^2 * (L*t)^2 * vol (n+1) ≤ _
  have ht0 := ht.1
  have hx := vol_pos (n+1)
  linarith only [mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ L^2*vol (n+1)*t*p t^2 by positivity)]

end
end XorOpenProblems.Weighted
