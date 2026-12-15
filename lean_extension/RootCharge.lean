module

public import RootVariation

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The incoming part of the weighted square. Its integral equals
the sum of the coordinates in the higher sector. -/
open Finset
variable {j : ℕ} {R : ℝ} {F : Vec (j+1) → ℝ}

def incoming (R : ℝ) (F : Vec (j+1) → ℝ) (X : Vec j) :=
  (↑(j+1:ℕ):ℝ) * (∫ x,small (R+1) x * row F x X^2)

lemma cost_coordinate (hf : Fit R F) (hr : 0 < R) (i : Fin (j+1)) :
    Integrable (fun x => small (R+1) (x i)*F x^2) :=
  hf.int (((small_bdd (by positivity : 0 ≤ R+1)).comp
    (u:=fun x : Vec (j+1) => x i) (measurable_pi_apply i)).mul hf.toBFn.sq)
      (fun x h => by simp [h])

lemma incoming_int (hf : Fit R F) (hr : 0 < R) : Integrable (incoming R F) := by
  have h := (slice_integrable (Fin.last j)
    (cost_coordinate hf hr (Fin.last j))).swap.integral_prod_left
  simp only [Function.comp_apply,Prod.fst_swap,Prod.snd_swap,Fin.insertNth_apply_same] at h
  exact h.const_mul _

lemma incoming_eq (hf : Test R F) (hr : 0 < R) :
    (∫ X,incoming R F X) = paid (R+1) F := by
  have hi := cost_coordinate hf.toFit hr
  have hh (i : Fin (j+1)) :
      (∫ x,small (R+1) (x i)*F x^2) =
      ∫ X,∫ t,small (R+1) t * row F t X^2 := by
    rw [slice_integral i (hi i),integral_integral_swap (slice_integrable i (hi i))]
    simp only [Fin.insertNth_apply_same,hf.sym.insert,row_join hf.sym]
  unfold incoming paid spent
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,integral_const_mul]

lemma spent_full {X : Vec j} (hx : X ∈ scaledSimplex j R) :
    spent (R+1) X = ∑ i,X i := by
  apply sum_congr rfl
  intro i _
  have h := (single_le_sum (f:=X) (fun t _ => hx.1 t) (mem_univ i)).trans hx.2
  exact ite_eq_left ⟨hx.1 i,by linarith only [h]⟩

lemma incoming_nn (F : Vec (j+1) → ℝ) (R : ℝ) (X : Vec j) : 0 ≤ incoming R F X :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun t =>
    mul_nonneg (small_pos _ t) (sq_nonneg _))

lemma row_charge_int (hf : Fit R F) (hr : 0 < R) (X : Vec j) :
    Integrable (fun x => small (R+1) x*row F x X^2) := by
  have hb : BFn (fun x => row F x X) := hf.toBFn.rows measurable_id measurable_const
  refine ((small_bdd (by positivity : 0 ≤ R+1)).mul hb.sq).extInt
    measurableSet_Icc (isCompact_Icc (a:=0) (b:=R)).measure_lt_top.ne ?_
  intro x hx
  by_contra hh
  exact hx (by simp [hf.row_off hh])

lemma row_charge (hf : Fit R F) (hr : 0 < R) (X : Vec j) (a s : ℝ) :
    (∫ x in Icc a s,(↑(j+1:ℕ):ℝ)*x*row F x X^2) ≤ incoming R F X := by
  have he (x : ℝ) : x*row F x X^2 = small (R+1) x*row F x X^2 := by
    by_cases hx : x ∈ Icc 0 R
    · rw [small,ite_eq_left (show x ∈ Ico 0 (R+1) from ⟨hx.1,by linarith only [hx.2]⟩)]
    simp [hf.row_off hx]
  simp_rw [mul_assoc,he]
  rw [integral_const_mul,incoming]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (fun _ => mul_nonneg (small_pos _ _) (sq_nonneg _)))
    (row_charge_int hf hr X)) (Nat.cast_nonneg _)

end
end XorOpenProblems.Ladder
