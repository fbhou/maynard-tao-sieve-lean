module

public import MaynardTaoAnalytic.CellSlice

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Orthogonal partition by the exact set of coordinates above t.
On an active line every other comparison with the threshold stays fixed. -/
open Finset
variable {n : ℕ} {t : ℝ} {F : Vec n → ℝ}

def high (t : ℝ) (x : Vec n) := univ.filter fun i => t < x i
def piece (t : ℝ) (S : Finset (Fin n)) (F : Vec n → ℝ) :=
  {x | high t x = S}.indicator F
def above (i : Fin n) (t : ℝ) (F : Vec n → ℝ) := {x | t < x i}.indicator F

lemma high_mem (t : ℝ) (x : Vec n) (i : Fin n) : i ∈ high t x ↔ t < x i := by simp [high]

lemma piece_good (hf : Trial F) (t : ℝ) (S : Finset (Fin n)) : Trial (piece t S F) := by
  apply hf.cut
  have he : {x : Vec n | high t x = S} =
      ⋂ i, {x : Vec n | t < x i ↔ i ∈ S} := by ext; simp [Finset.ext_iff,high_mem]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ S
  · simp only [hi,iff_true]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · simp only [hi,iff_false,not_lt]
    exact measurableSet_le (measurable_pi_apply i) measurable_const

lemma above_good (hf : Trial F) (t : ℝ) (i : Fin n) : Trial (above i t F) :=
  hf.cut (measurableSet_lt measurable_const (measurable_pi_apply i))

lemma piece_support (hf : Trial F) (t : ℝ) (S : Finset (Fin n)) (x : Vec n)
    (hx : piece t S F x ≠ 0) : (∀ j ∈ S,t < x j) ∧ ∑ j,x j ≤ 1 := by
  have he : high t x = S := by
    by_contra h;exact hx (Set.indicator_of_notMem h _)
  rw [piece,Set.indicator_of_mem (show x ∈ {v | high t v = S} from he)] at hx
  subst S
  exact ⟨fun j h => (high_mem _ _ _).mp h,(hf.supp x hx).2⟩

lemma piece_line {i : Fin n} (x : Vec n) (hi : i ∈ high t x) (F : Vec n → ℝ) :
    line i (piece t (high t x) F) x = line i (above i t F) x := by
  unfold line;congr 1;ext y
  have he : high t (Function.update x i y) = high t x ↔ t < y := by
    constructor
    · intro h
      have hm := h.symm ▸ hi
      simpa only [high_mem,Function.update_self] using
        (show i ∈ high t (Function.update x i y) from hm)
    · intro h
      ext j
      by_cases hj : j = i
      · subst j;simpa only [high_mem,Function.update_self,h,true_iff] using
          ((high_mem t x i).mp hi)
      · simp only [high_mem,Function.update_of_ne hj]
  simp only [piece,above,Set.indicator,Set.mem_ofPred_eq,he,Function.update_self]

lemma piece_sum (i : Fin n) (t : ℝ) (x : Vec n) (F : Vec n → ℝ) :
    ∑ S : Finset (Fin n), (if i ∈ S then piece t S F x * line i (piece t S F) x else 0) =
      above i t F x * line i (above i t F) x := by
  rw [sum_eq_single_of_mem (high t x) (mem_univ _)]
  · by_cases hi : i ∈ high t x
    · rw [ite_eq_left hi,piece_line x hi]
      simp only [piece,above,Set.indicator,Set.mem_ofPred_eq,(high_mem _ _ _).mp hi,ite_true]
    · rw [ite_eq_right hi]
      simp [above,mt (high_mem t x i).mpr hi]
  · intro S _ h
    simp [piece,Ne.symm h]

lemma partition_identity (hf : Trial F) (t : ℝ) :
    ∑ i,energy i (above i t F) =
      ∑ S : Finset (Fin n), ∑ i ∈ S,energy i (piece t S F) := by
  have he (S : Finset (Fin n)) : (∑ i ∈ S,energy i (piece t S F)) =
      ∑ i, if i ∈ S then energy i (piece t S F) else 0 := by
    rw [← sum_filter];simp
  simp_rw [he]
  rw [sum_comm (s:=univ (α:=Finset (Fin n)))]
  refine sum_congr rfl fun i _ => ?_
  unfold energy
  have hrewrite (S : Finset (Fin n)) : (if i ∈ S then ∫ x,piece t S F x * line i (piece t S F) x else 0) =
      ∫ x, if i ∈ S then piece t S F x * line i (piece t S F) x else 0 := by
    by_cases h : i ∈ S <;> simp [h]
  simp_rw [hrewrite]
  have hi (S : Finset (Fin n)) (_ : S ∈ (univ : Finset (Finset (Fin n)))) :
      Integrable (fun x => if i ∈ S then piece t S F x * line i (piece t S F) x else 0)
        volume := by
    by_cases h : i ∈ S
    · simp only [ite_eq_left h];exact (piece_good hf t S).mixed_int (piece_good hf t S) i
    · simp [h]
  rw [← integral_finsetSum _ hi]
  simp_rw [piece_sum]

def highCost (t : ℝ) (x : Vec n) :=
  Mk_val (high t x).card * rest (high t x) 1 t x

lemma cost_point (F : Vec n → ℝ) (t : ℝ) (x : Vec n) :
    (∑ S : Finset (Fin n),Mk_val S.card*(rest S 1 t x * (piece t S F x)^2)) =
      highCost t x * F x ^ 2 := by
  rw [sum_eq_single_of_mem (high t x) (mem_univ _)]
  · simp [piece,highCost,mul_assoc]
  · intro S _ h
    simp [piece,Ne.symm h]

lemma high_cost_int (hf : Trial F) (ht : 0 ≤ t) :
    Integrable (fun x => highCost t x * F x^2) volume := by
  simp_rw [← cost_point]
  exact integrable_finsetSum _ fun S _ => (rest_int (piece_good hf t S) le_rfl ht
    (piece_support hf t S)).const_mul _

theorem high_energy_bound (hf : Trial F) (ht : 0 ≤ t) :
    ∑ i,energy i (above i t F) ≤ ∫ x,highCost t x * F x^2 := by
  rw [partition_identity hf t]
  simp_rw [← cost_point]
  have hi (S : Finset (Fin n)) (_ : S ∈ (univ : Finset (Finset (Fin n)))) :=
    (rest_int (piece_good hf t S) le_rfl ht (piece_support hf t S)).const_mul (Mk_val S.card)
  rw [integral_finsetSum _ hi]
  refine sum_le_sum fun S _ => ?_
  rw [integral_const_mul]
  exact active_bound (piece_good hf t S) le_rfl ht (piece_support hf t S)

lemma Trial.energy_J {F : Vec (n+1) → ℝ} (hf : Trial F) (i : Fin (n+1)) :
    energy i F = J_func i F := by
  rw [hf.energy_eq,inner_A_op_self]
  exact integral_congr_ae ((T_congr i hf.ae).pow_const 2)

lemma Trial.J_int {F : Vec (n+1) → ℝ} (hf : Trial F) (i : Fin (n+1)) :
    Integrable (fun y => (T_op i F y)^2) volume :=
  (T_op_sq_integrable _ hf.lift).congr ((T_congr i hf.ae).pow_const 2)

end
end MaynardTaoAnalytic.Empirical
