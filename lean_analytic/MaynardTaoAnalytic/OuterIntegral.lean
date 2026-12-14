module

public import MaynardTaoAnalytic.RowProduct
public import MaynardTaoAnalytic.RowMismatch

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The gain from retaining the old marginal outside the short interval. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D y t : ℝ} {F : Vec (n+1) → ℝ}

lemma Model.outer_column (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) (hb : 0 < B)
    (hy : y ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (2*(w m D t*response B F t) - J B F*w m D t^2)/B -
      (J B F*(w m D t^2*ell m D t) + m*y/D*(J B F*w m D t^2))/m ≤
    ∫ z in Icc y 1,2*shape m D t*corr F t (t+z) -
          shape m D t^2 * response B F (t+z) := by
  let v := fun z => 2*w m D t*corr F t z - w m D t^2*response B F z
  have hc := hf.toFit.corr_right t
  have he := hf.toFit.resp_bdd B
  have hv : BFn v :=
    ((BFn.const _).mul hc).sub ((BFn.const _).mul he)
  have hv' (z : ℝ) (hz : 1 < z) : v z = 0 := by
    simp [v,hf.toFit.corr_off t hz,hf.toFit.resp_off B hz]
  have hi : (∫ z in Icc (0:ℝ) 1,v z) =
      (2*(w m D t*response B F t) - J B F*w m D t^2)/B := by
    unfold v
    rw [integral_sub ((hc.intervalInt _ _).integrable.const_mul _)
      ((he.intervalInt _ _).integrable.const_mul _),integral_const_mul,integral_const_mul,
      eq_div_iff hb.ne',← hf.toFit.corr_int t B,← hf.toFit.resp_int B]
    ring
  have hyt := add_nonneg hy.1 ht.1
  have hj : (∫ z in Icc (0:ℝ) (y+t),v z) ≤
      (J B F*(w m D t^2*ell m D t) + m*y/D*(J B F*w m D t^2))/m := by
    refine (setIntegral_mono_on (hv.intervalInt _ _)
      ((w_cont hm0 hd0 le_rfl).integrableOn_Icc.integrable.mul_const (p F t))
      measurableSet_Icc (fun _ hz => hf.corr_cap hm hd hm0 hd0 hz.1 t (w m D t))).trans ?_
    rw [integral_mul_const,w_int_zero hm0 hd0 hyt,add_comm y t]
    have hz := ell_add_le hm0 hd0 hy.1 ht.1
    have hl := mul_le_mul (div_le_div_of_nonneg_right hz hm0.le)
      (hf.row_cap hm hd hm0 hd0 ht.1) (show 0 ≤ p F t from mass_pos _)
      (div_nonneg (add_nonneg (ell_nonneg hm0 hd0 ht.1)
        (div_nonneg (mul_nonneg hm0.le hy.1) hd0.le)) hm0.le)
    exact hl.trans_eq (by ring)
  simp_rw [shape_eq ht,add_comm t]
  change _ ≤ ∫ z in Icc y 1,v (z+t)
  rw [hv.translate hv' hy ht.1,hi]
  exact sub_le_sub_left hj _

lemma Model.weighted_response (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) :
    1 ≤ ∫ t in Icc (0:ℝ) 1,w m D t*response B F t := by
  have hw : IntegrableOn (fun t => w m D t*response B F t) (Icc (0:ℝ) 1) := by
    refine (((shape_fn hm0 hd0).mul (hf.toFit.resp_bdd B)).intervalInt 0 1).congr_fun
      (fun t ht => ?_) measurableSet_Icc
    simp only [shape_eq ht]
  exact hf.p_int.ge.trans (setIntegral_mono_on (hf.toFit.p_bdd.intervalInt _ _) hw
    measurableSet_Icc (fun _ ht => hf.p_le hm hd hm0 hd0 ht.1))

end
end MaynardTaoAnalytic.Relative

