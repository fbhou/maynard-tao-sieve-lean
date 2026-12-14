module

public import MaynardTaoAnalytic.RowPrimitives
public import MaynardTaoAnalytic.LayerGain

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrated loss in the scalar majorant for the sections. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D : ℝ} {F : Vec (n+1) → ℝ}

def excess (T D J : ℝ) := J/(T*D)-1
def defect (m D B : ℝ) (F : Vec (n+1) → ℝ) (t : ℝ) :=
  J B F*w m D t^2-p F t

lemma J_nonneg (B : ℝ) (F : Vec (n+1) → ℝ) : 0 ≤ J B F :=
  mul_nonneg (sq_nonneg _) (mass_pos _)

lemma Fit.defect_int (hf : Fit 1 F) (B : ℝ) (hm : 0 < m) (hd : 0 < D) {x y : ℝ}
    (hx : 0 ≤ x) : IntegrableOn (defect m D B F) (Icc x y) := by
  exact minusInt (((w_cont hm hd hx).pow 2).integrableOn_Icc.integrable.const_mul _)
    (hf.p_bdd.intervalInt _ _)

lemma Model.defect_total {u : Fin (n+1) → ℝ} (hf : Model u T F)
    (B : ℝ) (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) :
    (∫ t in Icc (0:ℝ) 1,defect m D B F t) = excess T D (J B F) := by
  unfold defect
  have hw : IntegrableOn (fun t => w m D t ^2) (Icc (0:ℝ) 1) := ((w_cont hm hd le_rfl).pow 2).integrableOn_Icc
  rw [integral_sub (hw.integrable.const_mul _)
    (hf.toFit.p_bdd.intervalInt _ _),integral_const_mul,w_sq_unit hm hd ht,hf.p_int,excess]
  ring

lemma Model.excess_nonneg (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) : 0 ≤ excess T D (J B F) := by
  rw [← hf.defect_total B hm0 hd0 (by linarith)]
  exact setIntegral_nonneg measurableSet_Icc fun _ h =>
    sub_nonneg.mpr (hf.row_cap hm hd hm0 hd0 h.1)

lemma Model.defect_shift (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in Icc (0:ℝ) 1,defect m D B F (t+y)) ≤ excess T D (J B F)+J B F/m^2 := by
  let L := defect m D B F
  have hL : ∀ t,0 ≤ t → 0 ≤ L t := fun _ h => sub_nonneg.mpr (hf.row_cap hm hd hm0 hd0 h)
  have hh := hf.toFit.defect_int (y:=1+y) B hm0 hd0 le_rfl
  have hp : 1 ≤ 1+y := by linarith
  have hu : (∫ z in Icc (0:ℝ) (1+y),L z) =
      (∫ z in Icc (0:ℝ) 1,L z)+∫ z in Icc 1 (1+y),L z := by
    have hi : IntervalIntegrable L volume 0 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le
      zero_le_one).mpr (hf.toFit.defect_int B hm0 hd0 le_rfl)
    have hj : IntervalIntegrable L volume 1 (1+y) := (intervalIntegrable_iff_integrableOn_Icc_of_le
      hp).mpr (hf.toFit.defect_int B hm0 hd0 zero_le_one)
    simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le hp,← intervalIntegral.integral_of_le (zero_le_one.trans hp)]
    exact (intervalIntegral.integral_add_adjacent_intervals hi hj).symm
  rw [trans_int _ zero_le_one,zero_add,← hf.defect_total B hm0 hd0 (by linarith)]
  have hs : Icc y (1+y) ⊆ Icc (0:ℝ) (1+y) := Icc_subset_Icc_left hy
  have hl := setIntegral_mono_set hh (show 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) (1+y))] L by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h;exact hL t h.1)
    (Eventually.of_forall fun x => @hs x)
  refine hl.trans (hu.le.trans (add_le_add le_rfl ?_))
  have he : IntegrableOn (fun t => J B F*w m D t ^ 2) (Icc 1 (1+y)) := (((w_cont (b:=1+y) hm0 hd0 zero_le_one).pow 2).integrableOn_Icc.integrable.const_mul (J B F))
  refine (setIntegral_mono_on (hf.toFit.defect_int B hm0 hd0 zero_le_one) he
    measurableSet_Icc (fun z _ => sub_le_self _ (mass_pos _))).trans ?_
  rw [integral_const_mul,w_sq_int hm0 hd0 zero_le_one hp]
  have h₁ : w m D 1 ≤ 1/m := by
    simp only [w,mul_one,← one_div];exact one_div_le_one_div_of_le hm0 (by linarith)
  have h₂ : (w m D 1-w m D (1+y))/m ≤ (1/m)/m :=
    div_le_div_of_nonneg_right ((sub_le_self _ (w_pos hm0 hd0 (by linarith : 0 ≤ 1+y)).le).trans h₁) hm0.le
  exact (mul_le_mul_of_nonneg_left h₂ (J_nonneg B F)).trans_eq (by ring)

end
end MaynardTaoAnalytic.Relative

