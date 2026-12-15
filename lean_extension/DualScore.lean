module

public import LiftError

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dual objective at a nonnegative shift of the norm. A new section
can be chosen independently on any measurable part of the t interval. -/
variable {n : ℕ} {h : Vec (n+3) → ℝ} {F : Vec (n+4) → ℝ} {t : ℝ}

def score (m : ℝ) (h : Vec (n+3) → ℝ) (F : Vec (n+4) → ℝ) :=
  2*dot (marginal F) h - (m*mass F-qForm (Fin.snoc (units (n+3)) 0) F)
def valueAt (m : ℝ) (h f : Vec (n+3) → ℝ) :=
  2*dot f h - (m*mass f-qForm (units (n+3)) f)

lemma score_rows (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) :
    score m h F = ∫ t in Icc (0:ℝ) 1,valueAt m h (row F t) := by
  have hp := (hf.q_int (units (n+3))).integrableOn (s:=Icc (0:ℝ) 1)
  have hq := (hf.mass_int.integrableOn (s:=Icc (0:ℝ) 1)).integrable.const_mul m
  have hr := ((hf.dot_int hh).intervalInt 0 1).integrable.const_mul 2
  rw [score,hf.q_rows,hf.mass_rows,hf.dot_marg hh,zero_mul,add_zero,
    ←integral_const_mul,←integral_const_mul,←integral_sub hq hp,←integral_sub hr (hq.sub' hp)]
  rfl

lemma score_int (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) :
    IntegrableOn (fun t => valueAt m h (row F t)) (Icc (0:ℝ) 1) := by
  have hp := (hf.q_int (units (n+3))).integrableOn (s:=Icc (0:ℝ) 1)
  have hq := (hf.mass_int.integrableOn (s:=Icc (0:ℝ) 1)).integrable.const_mul m
  have hr := ((hf.dot_int hh).intervalInt 0 1).integrable.const_mul 2
  exact hr.sub' (hq.sub' hp)

lemma split_score (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) (ht : t ∈ Icc (0:ℝ) 1) :
    score m h F = (∫ r in Ioo (0:ℝ) t,valueAt m h (row F r))+
      ∫ r in Ioo t 1,valueAt m h (row F r) := by
  have hi := score_int m hh hf
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hi.mono_set (Icc_subset_Icc le_rfl ht.2))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (hi.mono_set (Icc_subset_Icc ht.1 le_rfl))
  rw [score_rows m hh hf,integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioo,
    ←integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le ht.1,
    ←intervalIntegral.integral_of_le ht.2,intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

lemma score_square (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) :
    score m h F = mass h-formVal m (vector F) (vector F)-
      ‖vector (marginal F)-vector h‖^2 := by
  have hq : qForm (units (n+4)) F =
      qForm (Fin.snoc (units (n+3)) 0) F+mass (marginal F) := by
    simp only [qForm,Fin.sum_univ_castSucc,Fin.snoc_last,Fin.snoc_castSucc,units,zero_mul,
      one_mul,hf.energy_last,add_zero]
  have he : formVal m (vector F) (vector F)=m*mass F-qForm (units (n+4)) F := by
    rw [formVal,real_inner_self_eq_norm_sq,vector_mass hf,vector_eq hf,Marked.raw_form hf.trial]
  rw [score,he,hq,norm_sub_sq_real,vector_mass hf.marg,vector_mass hh,
    vector_dot hf.marg hh]
  ring

end
end XorOpenProblems.Transition
