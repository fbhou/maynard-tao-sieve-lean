module

public import MaynardTaoAnalytic.FiberAndRadiusBounds

@[expose] public section

/-! Exact polynomial action on the simplex for the divided-monomial
Krylov certificates of Papers III and IV. -/
namespace MaynardTaoAnalytic.Krylov
open Finset Set MeasureTheory
open scoped Classical RealInnerProductSpace BoundedContinuousFunction

noncomputable def dp (n : ℕ) (x : ℝ) := x^n / (n.factorial:ℝ)

lemma dp_deriv (n : ℕ) (x : ℝ) : HasDerivAt (dp (n+1)) (dp n x) x := by
  have h := ((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial:ℝ)
  convert h using 1
  · funext t; rfl
  simp only [dp, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp

lemma dp_beta (a b : ℕ) (L : ℝ) :
    (∫ t in (0:ℝ)..L, dp a (L-t) * dp b t) = dp (a+b+1) L := by
  induction a generalizing b with
  | zero =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := L) (fun t _ => dp_deriv b t)
      ((show Continuous (dp b) by unfold dp; fun_prop).intervalIntegrable _ _)
    simpa [dp] using h
  | succ a ih =>
    have hu (t : ℝ) : HasDerivAt (fun y => dp (a+1) (L-y)) (-dp a (L-t)) t := by
      simpa only [Function.comp_def, mul_neg_one] using
        (dp_deriv a (L-t)).comp t ((hasDerivAt_id' t).const_sub L)
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun y => dp (a+1) (L-y)) (u' := fun y => -dp a (L-y))
      (v := dp (b+1)) (v' := dp b) (fun t _ => hu t) (fun t _ => dp_deriv b t)
      ((show Continuous (fun t => -dp a (L-t)) by unfold dp; fun_prop).intervalIntegrable _ _)
      ((show Continuous (dp b) by unfold dp; fun_prop).intervalIntegrable _ _)]
    simp_rw [neg_mul, intervalIntegral.integral_neg, ih]
    rw [show a+1+b+1 = a+(b+1)+1 by omega]
    simp [dp]

lemma dp_add (n : ℕ) (x y : ℝ) :
    dp n (x+y) = ∑ i ∈ range (n+1), dp (n-i) x * dp i y := by
  unfold dp
  rw [add_comm x y, add_pow, Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have h' : (n.choose i:ℝ) * i.factorial * (n-i).factorial = n.factorial := by exact_mod_cast h
  field_simp
  linarith [congrArg (fun z => z * x^(n-i) * y^i) h']

variable {k : ℕ}

noncomputable def monoRaw (a : ℕ) (v : Fin k → ℕ) (x : Fin k → ℝ) : ℝ :=
  dp a (1-∑ i, x i) * ∏ i, dp (v i) (x i)

noncomputable def monoC (a : ℕ) (v : Fin k → ℕ) : CSimplex k :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => monoRaw a v x.val, by
    have hc : Continuous (monoRaw a v) := by
      unfold monoRaw dp
      refine Continuous.mul (by fun_prop) (continuous_finsetProd _ ?_)
      intro i _; fun_prop
    exact hc.comp continuous_subtype_val⟩

noncomputable def monoL (a : ℕ) (v : Fin k → ℕ) := toL2 (monoC a v)

lemma ext_mono (a : ℕ) (v : Fin k → ℕ) :
    extSimplex (monoC a v) = (simplex k).indicator (monoRaw a v) := by
  ext x; by_cases hx : x ∈ simplex k
  · rw [extSimplex_of_mem _ hx, Set.indicator_of_mem hx]; rfl
  · rw [extSimplex_of_notMem _ hx, Set.indicator_of_notMem hx]

lemma mono_section (i : Fin (k+1)) (a : ℕ) (v : Fin (k+1) → ℕ) (y : Fin k → ℝ) :
    T_op i (extSimplex (monoC a v)) y =
      extSimplex (monoC (a+v i+1) (fun j => v (i.succAbove j))) y := by
  unfold T_op
  simp_rw [onSimplex_extSimplex, ext_mono]
  by_cases hy : y ∈ simplex k
  · let L := 1 - ∑ j, y j
    have hL : 0 ≤ L := sub_nonneg.mpr hy.2
    have he : (fun t : ℝ => (simplex (k+1)).indicator (monoRaw a v) (i.insertNth t y)) =
        (Set.Icc 0 L).indicator (fun t => dp a (L-t)*dp (v i) t * ∏ j, dp (v (i.succAbove j)) (y j)) := by
      ext t
      have hm : i.insertNth (α := fun _ => ℝ) t y ∈ simplex (k+1) ↔ t ∈ Set.Icc 0 L := by
        simp [mem_simplex_insertNth, hy, L]
      by_cases ht : t ∈ Set.Icc 0 L
      · rw [Set.indicator_of_mem (hm.mpr ht), Set.indicator_of_mem ht, monoRaw,
          Fin.sum_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [show 1 - (t + ∑ j, y j) = L-t by unfold L; ring, mul_assoc]
      · rw [Set.indicator_of_notMem (mt hm.mp ht), Set.indicator_of_notMem ht]
    rw [he, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hL, intervalIntegral.integral_mul_const, dp_beta,
      Set.indicator_of_mem hy]
    rfl
  · have h0 (t : ℝ) : i.insertNth (α := fun _ => ℝ) t y ∉ simplex (k+1) :=
      fun h => hy ((mem_simplex_insertNth i t y).mp h).1
    simp [h0, hy]

lemma mono_integral (a : ℕ) (v : Fin k → ℕ) :
    (∫ x, extSimplex (monoC a v) x) = 1 / ((k+a+∑ i, v i).factorial:ℝ) := by
  induction k generalizing a with
  | zero =>
    rw [ext_mono, integral_indicator (simplex_measurableSet _)]
    simp only [monoRaw, dp, univ_eq_empty, Finset.prod_empty, sum_empty, sub_zero, mul_one,
      one_pow, zero_add, add_zero]
    rw [setIntegral_const, smul_eq_mul]
    have hm : (volume : Measure (Fin 0 → ℝ)).real (simplex 0) = 1 := by
      have h := integral_one_simplex 0
      simpa [setIntegral_const] using h
    rw [hm, one_mul]
  | succ k ih =>
    let i := Fin.last k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
    have hp : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
    have hint : Integrable (fun p : ℝ × (Fin k → ℝ) => extSimplex (monoC a v) (e.symm p))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (extSimplex_integrable_vol _)
    rw [← hp.integral_comp' (g := extSimplex (monoC a v)), Measure.volume_eq_prod,
      integral_prod _ hint, integral_integral_swap hint]
    have hsec (y : Fin k → ℝ) :
        (∫ t, extSimplex (monoC a v) (e.symm (t,y))) =
          extSimplex (monoC (a+v i+1) (fun j => v (i.succAbove j))) y := by
      rw [← mono_section, T_op, onSimplex_extSimplex]; rfl
    simp_rw [hsec]
    rw [ih, Fin.sum_univ_succAbove v i]
    congr 3
    omega

lemma A_mono (a : ℕ) (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    A_op i (monoL a v) =
      ∑ y ∈ range (a+v i+1+1), monoL (a+v i+1-y) (Function.update v i y) := by
  unfold monoL
  rw [← toL2_A_C_op, ← map_sum]
  congr 1
  ext x
  let z := fun j => x.val (i.succAbove j)
  have hsum := Fin.sum_univ_succAbove x.val i
  have hz : z ∈ simplex k :=
    ⟨fun j => x.property.1 _, by unfold z; linarith [x.property.1 i, x.property.2]⟩
  rw [A_C_op_apply, A_raw, mono_section, extSimplex_of_mem _ hz]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  change monoRaw (a+v i+1) (fun j => v (i.succAbove j)) z =
    ∑ y ∈ range (a+v i+1+1), monoRaw (a+v i+1-y) (Function.update v i y) x.val
  unfold monoRaw
  rw [show 1 - ∑ j, z j = (1-∑ j, x.val j) + x.val i by unfold z; linarith, dp_add, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_succAbove _ i, Function.update_self, mul_assoc]
  simp only [z, Function.update_of_ne (Fin.succAbove_ne i _)]

end MaynardTaoAnalytic.Krylov
