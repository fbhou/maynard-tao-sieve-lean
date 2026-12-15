module

public import WaveDiag

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The residual of a narrow lift consists of an error vanishing on the
marked face and one full marginal. -/
open Finset
variable {n : ℕ} {a : ℝ} {p : ℝ → ℝ}

def frozen (i : Fin (n+1)) (v : CSimplex n) :=
  Mk_val n • node i v - ∑ j ∈ univ.erase i,A_C_op j (node i v)
def hold (i : Fin (n+1)) (f : L2Simplex (n+1)) :=
  Mk_val n • f - T_del (units _) i f
def diffOp (n : ℕ) (f : L2Simplex (n+1)) :=
  Mk_val n • f - A_u (units _) f

lemma diff_pair (f g : L2Simplex (n+1)) : ⟪f,diffOp n g⟫ = form n f g := by
  rw [diffOp,inner_sub_right,real_inner_smul_right,form]

lemma diff_split (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    diffOp n f = hold i f - A_op i f := by
  rw [diffOp,hold,unit_split i,sub_add_eq_sub_sub]

lemma smooth_frozen (i : Fin (n+1)) {v : CSimplex n} (h : Smooth v) :
    Smooth (frozen i v) :=
  ((h.node i).smul _).sub (smooth_sum _ _ (fun j => (h.node i).axis j))

lemma insert_zero (i : Fin (n+1)) (v : CSimplex n) (y : Vec n) :
    extSimplex (node i v) (i.insertNth 0 y) = extSimplex v y := by
  by_cases h : y ∈ simplex n
  · have he := (mem_simplex_insertNth i 0 y).mpr ⟨h,le_rfl,sub_nonneg.mpr h.2⟩
    rw [node_row _ _ _ he]
    simp only [Fin.insertNth_apply_succAbove]
  rw [extSimplex_of_notMem _ (fun he => h ((mem_simplex_insertNth _ _ _).mp he).1),
    extSimplex_of_notMem v h]

lemma node_trace (i : Fin (n+2)) (v : CSimplex (n+1)) (j : Fin (n+1))
    (y : simplex (n+1)) (x : simplex (n+2)) (hx : x.1 = i.insertNth 0 y.1) :
    A_C_op (i.succAbove j) (node i v) x = A_C_op j v y := by
  rw [Face.line_formula,Face.line_formula]
  simp_rw [hx,←Fin.insertNth_update,insert_zero]

lemma frozen_zero (i : Fin (n+2)) {v : CSimplex (n+1)}
    (he : A_u_C (units (n+1)) v = Mk_val (n+1) • v)
    (x : simplex (n+2)) : frozen i v (Face.atZero i x) = 0 := by
  let y := eraseMap i x
  let z := Face.atZero i x
  have hz : z.1 = i.insertNth 0 y.1 := (Fin.insertNth_removeNth i 0 x.1).symm
  have hn : node i v z = v y := by
    have h := insert_zero i v y.1
    rw [←hz,extSimplex_of_mem _ z.2,extSimplex_of_mem _ y.2] at h
    exact h
  have hf : ∑ j,A_C_op j v y = Mk_val (n+1)*v y := by
    rw [← Face.units_apply,he];rfl
  have hr : (∑ j ∈ univ.erase i,A_C_op j (node i v) z) =
      ∑ j,A_C_op j v y := by
    rw [sum_erase_eq_sub (mem_univ _),Fin.sum_univ_succAbove
        (fun j => A_C_op j (node i v) z) i,add_sub_cancel_left]
    exact sum_congr rfl (fun j _ => node_trace i v j y z hz)
  change Mk_val (n+1)*node i v z - (∑ j ∈ univ.erase i,A_C_op j (node i v)) z = 0
  simp only [FunLike.coe_sum,Finset.sum_apply,hr,hf,hn,sub_self]

lemma frozen_bound (i : Fin (n+2)) {v : CSimplex (n+1)} (hv : Smooth v)
    (he : A_u_C (units (n+1)) v = Mk_val (n+1) • v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : simplex (n+2), |frozen i v x| ≤ L*x.1 i := by
  obtain ⟨L,hL,h⟩ := smooth_frozen i hv
  refine ⟨L,hL,fun x => ?_⟩
  have hx := h x (Face.atZero i x)
  have hdist : l1Dist x.1 (Face.atZero i x).1 = x.1 i := by
    change (∑ j, |x.1 j-Function.update x.1 i 0 j|) = _
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [hj])]
    rw [Function.update_self,sub_zero,abs_of_nonneg (x.2.1 i)]
  rwa [frozen_zero i he,sub_zero,hdist] at hx

lemma wave_axis {i j : Fin (n+1)} (hji : j ≠ i) (v : CSimplex n) (hp : BFn p) :
    (A_op j (wave i v hp) : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)]
       fun x => p (x i)*extSimplex (A_C_op j (node i v)) x := by
  refine ((atom_fit i v hp).trial.axis_ae j).trans ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
  rw [extSimplex_of_mem _ hx,Face.line_formula,line,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [atom,Function.update_of_ne hji.symm]

lemma hold_ae (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) :
    (hold i (wave i v hp) : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)]
      fun x => p (x i)*extSimplex (frozen i v) x := by
  let u := wave i v hp
  let f := fun j => A_op j u
  have hz : ∀ᵐ x ∂ μSimplex (n+1), ∀ j ∈ univ.erase i,
     (f j : Vec (n+1) → ℝ) x = p (x i)*extSimplex (A_C_op j (node i v)) x := by
    apply (ae_ball_iff (univ.erase i).countable_toSet).mpr
    intro j hj
    exact wave_axis (mem_erase.mp hj).1 v hp
  unfold hold
  rw [core_sum]
  filter_upwards [Lp.coeFn_sub (Mk_val n • u) (∑ j ∈ univ.erase i,f j),
    Lp.coeFn_smul (Mk_val n) u, wave_ae i v hp, sum_L2_ae_eq (univ.erase i) f,
    hz,ae_restrict_mem (simplex_measurableSet _)] with x hx hy hw hq ht hm
  change ((Mk_val n • u-(∑ j ∈ univ.erase i,f j) : L2Simplex (n+1)) : Vec (n+1) → ℝ) x = _
  rw [hx,Pi.sub_apply,hy,Pi.smul_apply,smul_eq_mul, hq, sum_congr rfl ht,←mul_sum,
      show u x = atom i v p x from hw,atom,extSimplex_of_mem _ hm,extSimplex_of_mem _ hm]
  simp only [frozen,sub_apply,FunLike.coe_sum, Finset.sum_apply,FunLike.coe_smul,
             Pi.smul_apply,smul_eq_mul,extSimplex_of_mem _ hm]
  ring

lemma hold_sq (i : Fin (n+2)) (v : CSimplex (n+1))
    {L : ℝ} (h : ∀ x : simplex (n+2), |frozen i v x| ≤ L*x.1 i)
    (hp : Local a p) :
    ‖hold i (wave i v hp.toBFn)‖^2 ≤ L^2 * vol (n+1) * a * bill a p := by
  let g := hold i (wave i v hp.toBFn)
  let b := fun x : Vec (n+2) => p (x i)*extSimplex (frozen i v) x
  have hba : onSimplex _ g =ᵐ[volume] b := by
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp
      (hold_ae i v hp.toBFn)] with x hx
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
end XorOpenProblems.Count

