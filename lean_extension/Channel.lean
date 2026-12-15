module

public import Spike

@[expose] public section

namespace XorOpenProblems.Charge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Gap
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A single, unscaled lower-dimensional trial. The first part identifies
its weak limits. The second controls its self-pairing on the full simplex. -/

variable {n : ℕ}

def down (n : ℕ) : C(↥(simplex (n+1)), ↥(simplex n)) where
  toFun x := ⟨fun i => x.1 i.castSucc, fun _ => x.2.1 _, by
    have hx := x.2.2
    rw [Fin.sum_univ_castSucc] at hx
    exact (le_add_of_nonneg_right (x.2.1 _)).trans hx⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    exact fun i => (continuous_apply _).comp continuous_subtype_val

def column (v : CSimplex n) : CSimplex (n+1) := v.compContinuous (down n)
def trial (v : CSimplex n) (k : ℕ) : CSimplex (n+1) := spike n k * column v

lemma down_embed (y : simplex n) : down n (embedZero n y) = y := by
  apply Subtype.ext
  ext i
  change (Fin.last n).insertNth (α:=fun _ => ℝ) 0 y.1 i.castSucc = _
  exact (Fin.succAbove_last_apply i) ▸
    Fin.insertNth_apply_succAbove (α:=fun _ => ℝ) (Fin.last n) 0 y.1 i

lemma column_face (v : CSimplex n) : section0 (column v) = v := by
  ext y
  exact congrArg v (down_embed y)

lemma zero_down (x : simplex (n+1)) :
    atZero (Fin.last n) x = embedZero n (down n x) := by
  apply Subtype.ext
  change Function.update x.1 (Fin.last n) 0 =
    (Fin.last n).insertNth (α:=fun _ => ℝ) 0 (fun i => x.1 i.castSucc)
  ext j
  refine (Fin.last n).succAboveCases ?_ ?_ j
  · simp only [Function.update_self,Fin.insertNth_apply_same]
  · intro i
    rw [Function.update_of_ne ((Fin.last n).succAbove_ne i),Fin.insertNth_apply_succAbove]
    simp only [Fin.succAbove_last_apply]

lemma column_pair (v : CSimplex n) (h : CSimplex (n+1)) :
    ⟪toL2 (column v),toL2 h⟫ = ⟪toL2 v,toL2 (integrated h)⟫ := by
  rw [inner_ext,inner_ext]
  simp_rw [← ext_mult]
  rw [integrated_total]
  have he : integrated (column v*h) = v * integrated h := by
    ext y
    change A_C_op (Fin.last n) (column v*h) (embedZero n y) =
      v y * A_C_op (Fin.last n) h (embedZero n y)
    rw [line_formula,line_formula,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [ext_mult]
    let Y := Function.update (embedZero n y).1 (Fin.last n) t
    by_cases hy : Y ∈ simplex (n+1)
    · have hY : down n ⟨Y,hy⟩ = y := by
        apply Subtype.ext
        ext i
        change Function.update (embedZero n y).1 (Fin.last n) t i.castSucc = _
        rw [Function.update_of_ne (Fin.castSucc_ne_last _)]
        exact congrArg (fun z : simplex n => z.1 i) (down_embed y)
      rw [extSimplex_of_mem (column v) hy]
      exact congrArg (fun z => v z*extSimplex h Y) hY
    rw [extSimplex_of_notMem h hy,mul_zero,mul_zero]
  rw [he]

lemma trial_pair (v : CSimplex n) (h : CSimplex (n+1)) :
    Tendsto (fun k => ⟪toL2 (trial v k),toL2 h⟫) atTop
      (𝓝 ⟪toL2 v,toL2 (section0 h)⟫) := by
  have he : section0 (column v*h)=v*section0 h := by
    ext y
    change section0 (column v) y * section0 h y = v y*section0 h y
    rw [column_face]
  have hl := spike_weak (column v*h)
  rw [he] at hl
  simp_rw [inner_ext,← ext_mult,trial,mul_assoc]
  exact hl

def form (n : ℕ) (f g : L2Simplex (n+1)) :=
  Mk_val n * ⟪f,g⟫ - ⟪f,A_u (units (n+1)) g⟫

lemma form_symm (f g : L2Simplex (n+1)) : form n f g = form n g f := by
  unfold form
  have h : ⟪A_u (units _) f,g⟫ = ⟪f,A_u (units _) g⟫ := A_u_isSymmetric _ f g
  rw [← h,real_inner_comm g f, real_inner_comm g (A_u _ f)]

lemma form_add (f g h : L2Simplex (n+1)) :
    form n (f+g) h = form n f h + form n g h := by
  simp only [form,inner_add_left]
  ring

lemma field_face (h : CSimplex (n+2)) :
    section0 (A_u_C (units (n+2)) h) =
      A_u_C (units (n+1)) (section0 h) + integrated h := by
  ext y
  change A_u_C (units (n+2)) h (embedZero (n+1) y) =
    A_u_C (units (n+1)) (section0 h) y + A_C_op _ h (embedZero (n+1) y)
  rw [units_apply,Fin.sum_univ_castSucc,units_apply]
  simp_rw [line_trace]

lemma trial_form (v : CSimplex (n+1))
    (he : A_u (units (n+1)) (toL2 v) = Mk_val (n+1) • toL2 v)
    (h : CSimplex (n+2)) :
    Tendsto (fun k => form (n+1) (toL2 (trial v k)) (toL2 h)) atTop
      (𝓝 (-⟪toL2 (column v),toL2 h⟫)) := by
  have ht := ((trial_pair v h).const_mul (Mk_val (n+1))).sub
    (trial_pair v (A_u_C (units (n+2)) h))
  have hs : ⟪A_u (units _) (toL2 v),toL2 (section0 h)⟫ =
      ⟪toL2 v,A_u (units _) (toL2 (section0 h))⟫ := A_u_isSymmetric _ _ _
  rw [field_face,map_add,inner_add_right,toL2_A_u_C,toL2_A_u_C,← hs,he,
    real_inner_smul_left,← column_pair,sub_add_eq_sub_sub,sub_self,zero_sub] at ht
  exact ht

lemma off_line (i : Fin (n+1)) (hi : i ≠ Fin.last n) (v : CSimplex n)
    (x : simplex (n+1)) (k : ℕ) :
    A_C_op i (trial v k) x = spike n k x*A_C_op i (column v) x := by
  rw [line_formula,line_formula,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [trial,ext_mult]
  by_cases hu : Function.update x.1 i t ∈ simplex (n+1)
  · simp only [extSimplex_of_mem (spike n k) hu,spike_value,Function.update_of_ne hi.symm]
  rw [extSimplex_of_notMem (column v) hu,mul_zero,mul_zero]

lemma column_change (i : Fin (n+1)) (hi : i ≠ Fin.last n) (v : CSimplex n)
    (x : simplex (n+1)) :
    ‖A_C_op i (column v) (atZero (Fin.last n) x)-A_C_op i (column v) x‖ ≤
        ‖v‖*x.1 (Fin.last n) := by
  let y := atZero (Fin.last n) x
  have he : fiberUpper i y.1 = fiberUpper i x.1 + x.1 (Fin.last n) := by
    have hs : ∑ j, y.1 j = ∑ j,x.1 j - x.1 (Fin.last n) := by
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc x.1]
      change (∑ j : Fin n,Function.update x.1 (Fin.last n) 0 j.castSucc) +
        Function.update x.1 (Fin.last n) 0 (Fin.last n) = _
      simp_rw [Function.update_of_ne (Fin.castSucc_ne_last _),Function.update_self]
      ring
    rw [upper_total,upper_total,hs]
    change _ + Function.update x.1 (Fin.last n) 0 i = _
    rw [Function.update_of_ne hi]
    ring
  have hx := fiberUpper_nonneg i x.2
  have hy : fiberUpper i x.1 ≤ fiberUpper i y.1 := by
    rw [he]; exact le_add_of_nonneg_right (x.2.1 _)
  have h1 := along (j:=i) (x:=y) (column v) le_rfl hx hy
  have h2 := along (j:=i) (x:=y) (column v) hx hy le_rfl
  have hm : (∫ t in (0:ℝ)..fiberUpper i x.1, integrand i (column v) y t) =
      ∫ t in (0:ℝ)..fiberUpper i x.1, integrand i (column v) x t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    have hy' := (update_mem_simplex_iff i (fun j _ => y.2.1 j) t).mpr ⟨ht.1,ht.2.trans hy⟩
    have hx' := (update_mem_simplex_iff i (fun j _ => x.2.1 j) t).mpr ht
    rw [integrand,integrand,extSimplex_of_mem _ hy',extSimplex_of_mem _ hx']
    apply congrArg v
    apply Subtype.ext
    ext j
    change Function.update y.1 i t j.castSucc = Function.update x.1 i t j.castSucc
    by_cases hj : j.castSucc = i
    · simp [hj]
    rw [Function.update_of_ne hj,Function.update_of_ne hj]
    exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
  have hc : ‖∫ t in fiberUpper i x.1..fiberUpper i y.1, integrand i (column v) y t‖ ≤
      ‖v‖*|fiberUpper i y.1 - fiberUpper i x.1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hy] at ht
    have hu := (update_mem_simplex_iff i (fun j _ => y.2.1 j) t).mpr ⟨hx.trans ht.1.le,ht.2⟩
    rw [integrand,extSimplex_of_mem _ hu]
    exact v.norm_coe_le_norm _
  rw [A_C_op_eq_intervalIntegral,A_C_op_eq_intervalIntegral]
  change ‖(∫ t in (0:ℝ)..fiberUpper i y.1, integrand i (column v) y t)-
    (∫ t in (0:ℝ)..fiberUpper i x.1, integrand i (column v) x t)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,hm,add_sub_cancel_left]
  rw [he,add_sub_cancel_left,abs_of_nonneg (x.2.1 _)] at hc
  rw [he]
  exact hc

def error (v : CSimplex n) (k : ℕ) : CSimplex (n+1) :=
  Mk_val n • trial v k -
    (A_u_C (units (n+1)) (trial v k) - A_C_op (Fin.last n) (trial v k))

lemma error_bound (v : CSimplex (n+1))
    (he : A_u (units (n+1)) (toL2 v) = Mk_val (n+1) • toL2 v)
    (k : ℕ) (x : simplex (n+2)) :
    ‖error v k x‖ ≤ ((n+1:ℕ):ℝ)*(2*‖v‖) := by
  let l := Fin.last (n+1)
  let Y := atZero l x
  have hc : A_u_C (units (n+1)) v = Mk_val (n+1) • v := by
    apply toL2_injective
    rw [toL2_A_u_C,he,map_smul]
  have hv : ∑ i : Fin (n+1), A_C_op i.castSucc (column v) Y =
      Mk_val (n+1) * column v x := by
    unfold Y l
    rw [zero_down]
    simp_rw [line_trace,column_face]
    rw [← units_apply,hc]
    rfl
  let C := fun i : Fin (n+1) => spike (n+1) k x *
    (A_C_op i.castSucc (column v) Y - A_C_op i.castSucc (column v) x)
  have hq : error v k x = ∑ i,C i := by
    change Mk_val (n+1)*(spike (n+1) k x*column v x) -
      (A_u_C (units (n+2)) (trial v k) x - A_C_op l (trial v k) x) = _
    unfold C l
    rw [units_apply, Fin.sum_univ_castSucc,add_sub_cancel_right]
    simp_rw [off_line _ (Fin.castSucc_ne_last _)]
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,hv]
    ring
  rw [hq]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ : Fin (n+1), 2*‖v‖) ?_ (le_of_eq (by simp))
  apply Finset.sum_le_sum
  intro i _
  unfold C
  rw [norm_mul,spike_value, Real.norm_of_nonneg (pulse_nonneg _ _)]
  have hb := column_change i.castSucc (Fin.castSucc_ne_last i) v x
  refine (mul_le_mul_of_nonneg_left hb (pulse_nonneg k _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (pulse_mul k (x.2.1 (Fin.last (n+1)))) (norm_nonneg v)]

theorem diagonal_bound (v : CSimplex (n+1))
    (he : A_u (units (n+1)) (toL2 v) = Mk_val (n+1) • toL2 v) :
    ∃ C, ∀ k : ℕ, form (n+1) (toL2 (trial v k)) (toL2 (trial v k)) ≤ C := by
  let c := ‖v‖ * (((n+1:ℕ):ℝ)*(2*‖v‖))
  let h := BoundedContinuousFunction.const (↥(simplex (n+2))) c
  obtain ⟨C,hC⟩ := (spike_weak h).bddAbove_range
  refine ⟨C,fun k => ?_⟩
  let f := trial v k
  have hA : 0 ≤ ⟪toL2 f,A_op (Fin.last _) (toL2 f)⟫ := by
    rw [inner_A_op_self]
    exact integral_nonneg fun _ => sq_nonneg _
  have hb : form (n+1) (toL2 f) (toL2 f) ≤ ⟪toL2 f,toL2 (error v k)⟫ := by
    rw [form,error,map_sub,map_smul,map_sub,toL2_A_u_C,toL2_A_C_op,inner_sub_right,
        inner_sub_right,real_inner_smul_right]
    unfold f at *
    linarith
  refine hb.trans (le_trans ?_ (hC (Set.mem_range_self k)))
  rw [inner_ext]
  simp_rw [← ext_mult]
  refine integral_mono (extSimplex_integrable_vol _) (extSimplex_integrable_vol _) (fun x => ?_)
  by_cases hx : x ∈ simplex (n+2)
  · rw [extSimplex_of_mem _ hx,extSimplex_of_mem _ hx]
    let y : simplex (n+2) := ⟨x,hx⟩
    change spike (n+1) k y * column v y * error v k y ≤ spike (n+1) k y * c
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pulse_nonneg k _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul,← Real.norm_eq_abs,←Real.norm_eq_abs]
    exact mul_le_mul (v.norm_coe_le_norm (down _ y)) (error_bound v he k y)
      (norm_nonneg _) (norm_nonneg _)
  rw [extSimplex_of_notMem _ hx,extSimplex_of_notMem _ hx]

end
end XorOpenProblems.Charge

