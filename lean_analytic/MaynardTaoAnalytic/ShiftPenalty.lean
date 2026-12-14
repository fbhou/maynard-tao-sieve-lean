module

public import MaynardTaoAnalytic.LayerGain
public import MaynardTaoAnalytic.RowProduct

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The norm cost outside the innermost layer can be integrated
without any lower bound on the scale of the new coordinate. -/
open Set
variable {n : ℕ} {F : Vec (n+1) → ℝ} {m D T r : ℝ}

def tailNorm (m D : ℝ) (F : Vec (n+1) → ℝ) (y : ℝ) :=
  ∫ t in Icc (0:ℝ) 1,shape m D t^2*p F (t+y)

def budget (m D : ℝ) (F : Vec (n+1) → ℝ) (y : ℝ) :=
  2*(1/(m*y))^2 + 2*tailNorm m D F y

lemma Fit.tailNorm_fn (hf : Fit 1 F) (hm : 0 < m) (hd : 0 < D) :
    BFn (fun z : ℝ × ℝ => shape m D z.2^2*p F (z.2+z.1)) :=
  ((shape_fn hm hd).sq.comp measurable_snd).mul (hf.p_bdd.comp (measurable_snd.add measurable_fst))

lemma Fit.tailNorm_bdd (hf : Fit 1 F) (hm : 0 < m) (hd : 0 < D) :
    BFn (tailNorm m D F) :=
  (hf.tailNorm_fn hm hd).integrate (volume.restrict (Icc (0:ℝ) 1))

lemma Model.tailNorm_bound {u : Fin (n+1) → ℝ} (hf : Model u T F)
    (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ y in Icc r 1,tailNorm m D F y) ≤ 1/(T*D) := by
  have hi := (hf.toFit.tailNorm_fn hm hd).int
    ((volume.restrict (Icc r 1)).prod (volume.restrict (Icc (0:ℝ) 1)))
  have hw : IntegrableOn (fun t => w m D t^2) (Icc (0:ℝ) 1) :=
    ((w_cont hm hd le_rfl).pow _).integrableOn_Icc
  unfold tailNorm
  rw [integral_integral_swap hi,← w_sq_unit hm hd ht]
  refine setIntegral_mono_on hi.integral_prod_right hw measurableSet_Icc fun t h => ?_
  rw [integral_const_mul,shape_eq h]
  apply mul_le_of_le_one_right (sq_nonneg _)
  simp_rw [add_comm t]
  rw [hf.toFit.p_bdd.translate (fun _ => hf.toFit.p_off) hr h.1,hf.p_int]
  exact sub_le_self _ (integral_nonneg fun _ => mass_pos _)

lemma rec_cont (hm : 0 < m) (hr : 0 < r) {s : ℝ} :
    ContinuousOn (fun y => 1/(m*y)) (Icc r s) :=
  continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    fun _ h => (mul_pos hm (hr.trans_le h.1)).ne'

lemma Fit.budget_int (hf : Fit 1 F) (hm : 0 < m) (hd : 0 < D) (hr : 0 < r) :
    IntegrableOn (budget m D F) (Icc r 1) :=
  plusInt (((rec_cont hm hr).pow 2).integrableOn_Icc.integrable.const_mul _)
    (((hf.tailNorm_bdd hm hd).intervalInt _ _).integrable.const_mul _)

lemma Model.budget_bound {u : Fin (n+1) → ℝ} (hf : Model u T F)
    (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ y in Icc r 1,budget m D F y) ≤ 2*(1/(m^2*r)) + 2*(1/(T*D)) := by
  have h₁ : IntegrableOn (fun y => (1/(m*y))^2) (Icc r 1) :=
    ((rec_cont hm hr).pow 2).integrableOn_Icc
  have h₂ := (hf.toFit.tailNorm_bdd hm hd).intervalInt r 1
  unfold budget
  rw [integral_add (h₁.integrable.const_mul _) (h₂.integrable.const_mul _),
    integral_const_mul,integral_const_mul]
  linarith [w_sq_short hm hr hr1,hf.tailNorm_bound hm hd ht ⟨hr.le,hr1⟩]

end
end MaynardTaoAnalytic.Relative

