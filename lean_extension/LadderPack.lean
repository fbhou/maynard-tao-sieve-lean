module

public import LadderCost
public import MaynardTaoAnalytic.CountLevels

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A configuration with j large and k small positions. An arbitrary
enumeration is permitted in each group. -/

variable {n j k : ℕ}
abbrev Layout (j k n : ℕ) := (Fin j ⊕ Fin k) ≃ Fin n

def layout (h : j+k=n) : Layout j k n := finSumFinEquiv.trans (finCongr h)

def pack (e : Layout j k n) (X : Vec j) (Z : Vec k) : Vec n :=
  fun i => Sum.elim X Z (e.symm i)

@[simp] lemma pack_left (e : Layout j k n) (X : Vec j) (Z : Vec k) (i : Fin j) :
    pack e X Z (e (Sum.inl i)) = X i := by simp [pack]

@[simp] lemma pack_right (e : Layout j k n) (X : Vec j) (Z : Vec k) (i : Fin k) :
    pack e X Z (e (Sum.inr i)) = Z i := by simp [pack]

def combine (e : Layout j k n) : Vec j × Vec k ≃ᵐ Vec n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e)

lemma combine_eq (e : Layout j k n) (p : Vec j × Vec k) : combine e p = pack e p.1 p.2 := by
  ext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [combine,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,MeasurableEquiv.sumPiEquivProdPi]

lemma combine_preserving (e : Layout j k n) : MeasurePreserving (combine e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin j ⊕ Fin k => ℝ))

lemma pack_meas (e : Layout j k n) :
    Measurable (fun p : Vec j × Vec k => pack e p.1 p.2) := by
  simp_rw [← combine_eq e]
  exact (combine e).measurable

lemma pack_int (e : Layout j k n) (F : Vec n → ℝ) :
    (∫ x,F x) = ∫ p : Vec j × Vec k,F (pack e p.1 p.2) := by
  simp_rw [← combine_eq e]
  exact ((combine_preserving e).integral_comp' F).symm

lemma pack_integrable (e : Layout j k n) {F : Vec n → ℝ} (hf : Integrable F) :
    Integrable (fun p : Vec j × Vec k => F (pack e p.1 p.2)) (volume.prod volume) := by
  simp_rw [← combine_eq e,← Measure.volume_eq_prod]
  exact (combine_preserving e).integrable_comp_of_integrable hf

lemma pack_sum (e : Layout j k n) (X : Vec j) (Z : Vec k) (f : ℝ → ℝ) :
    (∑ i,f (pack e X Z i)) = (∑ i,f (X i)) + ∑ i,f (Z i) := by
  rw [←Equiv.sum_comp e (fun i => f (pack e X Z i)),Fintype.sum_sum_type]
  simp

lemma pack_total (e : Layout j k n) (X : Vec j) (Z : Vec k) :
    (∑ i,pack e X Z i) = (∑ i,X i) + ∑ i,Z i := pack_sum e X Z id

lemma pack_sym {F : Vec n → ℝ} (hf : Sym F) (e e' : Layout j k n) (X : Vec j) (Z : Vec k) :
    F (pack e X Z) = F (pack e' X Z) := by
  rw [← hf (pack e' X Z) (e.symm.trans e')]
  congr 1
  ext i
  simp [pack]

lemma pack_sym_left {F : Vec n → ℝ} (hf : Sym F) (e : Layout j k n) (Z : Vec k) :
    Sym (fun X => F (pack e X Z)) := by
  intro X σ
  let d := (Equiv.sumCongr σ.symm (Equiv.refl (Fin k))).trans e
  refine Eq.trans ?_ (pack_sym hf d e X Z)
  apply congrArg F
  ext i
  unfold pack d
  simp only [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.symm_symm]
  cases e.symm i <;> rfl

lemma pack_sym_right {F : Vec n → ℝ} (hf : Sym F) (e : Layout j k n) (X : Vec j) :
    Sym (fun Z => F (pack e X Z)) := by
  intro Z σ
  let d := (Equiv.sumCongr (Equiv.refl (Fin j)) σ.symm).trans e
  refine Eq.trans ?_ (pack_sym hf d e X Z)
  apply congrArg F
  ext i
  unfold pack d
  simp only [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.symm_symm]
  cases e.symm i <;> rfl

end
end XorOpenProblems.Ladder
