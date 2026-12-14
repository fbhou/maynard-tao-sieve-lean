module

public import MaynardTaoAnalytic.MarginalDual

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Copy a prescribed section into a strip at the origin. The old
trial is translated rigidly by the width of the strip. -/
open Set
variable {n : ℕ} {s z : ℝ} {F : Vec (n+1) → ℝ}

lemma BFn.join {g : ℝ → ℝ} (hg : BFn g) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ t in Icc a c,g t) = (∫ t in Icc a b,g t) + ∫ t in Icc b c,g t := by
  have hp {a b : ℝ} (h : a ≤ b) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
    exact hg.intervalInt _ _
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hbc,← intervalIntegral.integral_of_le (hab.trans hbc)]
  exact (intervalIntegral.integral_add_adjacent_intervals (hp hab) (hp hbc)).symm

def duplicate (F : Vec (n+1) → ℝ) (s z : ℝ) :=
  stack (fun t => if t ∈ Icc (0:ℝ) s then row F z else row F (t-s))

lemma Fit.duplicate (hf : Fit 1 F) (hs : 0 ≤ s) (z : ℝ) :
    Fit (1+s) (Relative.duplicate F s z) := by
  apply stack_fit
  · simp only [ite_apply]
    convert (hf.toBFn.rows (α:=ℝ × Vec n) (t:=fun _ => z) measurable_const measurable_snd).piece
      (hf.toBFn.rows (t:=fun x => x.1-s) (by fun_prop) measurable_snd)
      (s:=Prod.fst ⁻¹' Icc (0:ℝ) s) (measurable_fst measurableSet_Icc) using 1
    ext p;by_cases h : p.1 ∈ Icc (0:ℝ) s <;> simp only [mem_preimage,h,↓reduceIte]
  intro t x h
  split_ifs at h with ht
  · exact ⟨ht.1,((hf.row_unit z).widen (by linarith [ht.2] : 1 ≤ 1+s-t)).supp _ h⟩
  have ht' : t-s ∈ Icc (0:ℝ) 1 := by
    by_contra hh;rw [hf.row_off hh] at h;exact h rfl
  exact ⟨by linarith [ht'.1],((hf.row (t-s)).widen (by linarith : 1-(t-s) ≤ 1+s-t)).supp _ h⟩

lemma duplicate_integral (hs : 0 ≤ s) (z : ℝ) {u : (Vec n → ℝ) → ℝ}
    (hu : BFn (fun t => u (row F t))) :
    (∫ t in Icc (0:ℝ) (1+s),u (row (duplicate F s z) t)) =
      s*u (row F z) + ∫ t in Icc (0:ℝ) 1,u (row F t) := by
  have hb : BFn (fun t => u (row (duplicate F s z) t)) := by
    simp only [duplicate,row_stack,apply_ite u]
    convert (BFn.const (u (row F z))).piece (hu.comp (u:=fun t => t-s) (by fun_prop)) (s:=Icc (0:ℝ) s) measurableSet_Icc using 1
    ext t;by_cases h : t ∈ Icc (0:ℝ) s <;> simp only [h,↓reduceIte]
  rw [hb.join hs (by linarith : s ≤ 1+s)]
  congr 1
  · rw [setIntegral_congr_fun (g:=fun _ => u (row F z)) measurableSet_Icc
      (fun t h => by simp only [duplicate,row_stack,ite_eq_left h]),setIntegral_const,Measure.real,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal hs,smul_eq_mul]
  rw [integral_Icc_eq_integral_Ioc,setIntegral_congr_fun
    (g:=fun t => u (row F (t-s))) measurableSet_Ioc (fun t h => by
      simp only [duplicate,row_stack,ite_eq_right (show t ∉ Icc (0:ℝ) s from fun hh => h.1.not_ge hh.2)]),
    ← intervalIntegral.integral_of_le (by linarith : s ≤ 1+s),
    intervalIntegral.integral_comp_sub_right (fun t => u (row F t)) s,sub_self,add_sub_cancel_right,
    intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

end
end MaynardTaoAnalytic.Relative

