module

public import MaynardTaoAnalytic.RowPrimitives
public import MaynardTaoAnalytic.LayerGain

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The very short interval. The error here has length proportional to
D/T and is independent of how small the new increment is. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D d y : ℝ} {F : Vec (n+1) → ℝ}

lemma Model.edge_le (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 ≤ B) (hy : 0 ≤ y) :
    edge B F y ≤ T*y := by
  have h := setIntegral_mono_on ((hf.toFit.resp_bdd B).intervalInt 0 y)
    (integrableOn_const (C:=T) isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (fun z _ => hf.boundary ht hb z)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hy,mul_comm] at h
  exact h

lemma Model.cross_short (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 ≤ B)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hD : 0 < D) (hy : 0 ≤ y) :
    1-y*(T/D) ≤ cross F y := by
  have h₁ : (∫ z in Icc (0:ℝ) y,p F z) ≤ y*(T/D) := by
    have hp (z : ℝ) (hz : z ∈ Icc (0:ℝ) y) : p F z ≤ T/D := by
      rw [le_div_iff₀ hD]
      have h := (hf.p_den hm hd (z:=z)).trans (hf.boundary ht hb z)
      linarith [mul_nonneg (mul_nonneg hm0.le hz.1) (show 0 ≤ p F z from mass_pos _)]
    refine (setIntegral_mono_on (hf.toFit.p_bdd.intervalInt 0 y)
      (integrableOn_const (C:=T/D) isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hp).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hy]
  refine (sub_le_sub_left h₁ 1).trans ?_
  rw [← hf.p_shift hy]
  exact setIntegral_mono_on ((hf.toFit.p_bdd.shift y).intervalInt _ _)
    ((hf.toFit.corr_shift y).intervalInt _ _) measurableSet_Icc
    (fun t h => hf.corr_ge h.1 (le_add_of_nonneg_right hy))

lemma Model.penalty_zero {u : Fin (n+1) → ℝ} (hf : Model u T F) (hy : 0 ≤ y) (c : ℝ) :
    penalty F y c (fun _ => 0) ≤ c^2 := by
  simp only [penalty,add_zero,integral_const_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf.p_shift_le hy) (sq_nonneg c)

theorem Model.short_gain (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 ≤ B)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hD : 0 < D)
    (hd0 : 0 < d) (hy : 0 ≤ y) :
    w T d y - 2/D ≤ gain B d F y (w T d y) (fun _ => 0) := by
  have ht0 : 0 < T := by linarith
  have hc := w_pos ht0 hd0 hy
  have he : (d+T*y)*w T d y = 1 := mul_inv_cancel₀ (by positivity)
  have hp : w T d y*(T*y) ≤ 1 := by linarith [mul_pos hd0 hc]
  have hr := hf.toFit.gain_eq B d (w T d y) hy (BFn.const 0)
  rw [hr,show outer B F (fun _ => 0) y = 0 by simp [outer]]
  have h₁ := mul_le_mul_of_nonneg_left (hf.cross_short ht hb hm hd hm0 hD hy)
    (show 0 ≤ 2*w T d y by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hf.edge_le ht hb hy) (sq_nonneg (w T d y))
  have h₃ := mul_le_mul_of_nonneg_left (hf.penalty_zero hy (w T d y)) hd0.le
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂,h₃,congrArg (w T d y * ·) he,
    mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hD.le)]

end
end MaynardTaoAnalytic.Relative

