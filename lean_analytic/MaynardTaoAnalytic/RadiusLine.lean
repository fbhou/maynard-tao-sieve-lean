module

public import MaynardTaoAnalytic.RadiusBox

@[expose] public section

namespace MaynardTaoAnalytic.Radial
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A pointwise lower bound on every line in the truncated product. -/
open Set
open MaynardTaoAnalytic.Relative (BFn)
variable {n : ℕ} {a : Vec n} {L : ℝ} {x : Vec n}

lemma prod_update (ha : ∀ i,0 < a i) (hx : x ∈ box n L) (i : Fin n) (t : ℝ) :
    prodInv a (Function.update x i t) = prodInv a x*(a i+x i)/(a i+t) := by
  have hp := add_pos_of_pos_of_nonneg (ha i) (hx.1 i)
  unfold prodInv
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (a j+x j)⁻¹) (Finset.mem_univ i),
      Function.update_self]
  have he : ∏ j ∈ Finset.univ.erase i,(a j+Function.update x i t j)⁻¹ =
      ∏ j ∈ Finset.univ.erase i,(a j+x j)⁻¹ :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he,div_eq_mul_inv]
  have hh (P : ℝ) : (a i+x i)⁻¹ * P * (a i+x i) = P := by
    rw [mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul]
  rw [hh,mul_comm]

def weight (a x : Vec n) := exp (-(∑ i,x i)) * prodInv a x ^ 2

lemma weight_nonneg (a x : Vec n) : 0 ≤ weight a x :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

lemma line_test (ha : ∀ i,0 < a i) (hx : x ∈ box n L) (i : Fin n)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) (2*L)) (ht : t ∈ Icc (0:ℝ) L) :
    weight a x * (a i+x i) * strip (a i) L s t ≤
      trial a L (s,x)*trial a L (move i (s,x) t) := by
  by_cases h : s ∈ Icc t (t+L)
  · have hy : Function.update x i t ∈ box n L := by
      constructor
      · intro j
        by_cases he : j = i
        · subst j;simpa using ht.1
        rw [Function.update_of_ne he];exact hx.1 _
      intro j
      by_cases he : j = i
      · subst j;simpa using ht.2
      rw [Function.update_of_ne he];exact hx.2 _
    have hv : move i (s,x) t ∈ full n L := by
      refine ⟨?_,hy⟩
      change s+x i-t ∈ Icc (0:ℝ) (2*L)
      constructor <;>linarith [h.1,h.2,show 0 ≤ x i from hx.1 i,show x i ≤ L from hx.2 i]
    rw [strip,indicator_of_mem h,trial_eq hs hx,trial,indicator_of_mem hv,rad_move]
    change _ ≤ _ * (exp _ * prodInv a (Function.update x i t))
    rw [prod_update ha hx]
    apply le_of_eq
    have he : exp (-rad (s,x)/2) ^ 2 = exp (-(∑ i,x i))*exp (-s) := by
      rw [sq,← exp_add,← exp_add];congr 1;unfold rad;ring
    unfold weight
    rw [mul_mul_mul_comm,← sq,he];ring
  rw [strip,indicator_of_notMem h,mul_zero]
  exact mul_nonneg (trial_pos ha _ _) (trial_pos ha _ _)

lemma move_int {f : State n} {b : ℝ} (hf : Good b f) (i : Fin n) (p : Space n) :
    Integrable (fun t => f (move i p t)) := by
  have hb : BFn f := ⟨hf.meas,hf.bdd⟩
  have hv : Measurable (move i p) := by
    unfold move
    exact Measurable.prodMk (by fun_prop) (Measurable.of_eval fun j => by
      by_cases hj : j = i
      · subst j;simp only [Function.update_self];fun_prop
      simp only [Function.update_of_ne hj];fun_prop)
  refine (hb.comp hv).extInt (s:=Icc (0:ℝ) b) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    (fun t h => ?_)
  have hr := hf.supp _ h
  have ht : (move i p t).2 i ∈ Icc (0:ℝ) b := ⟨hr.2.1 _,(hr.bounds _).1.trans hr.2.2⟩
  simpa [move] using ht

lemma good_section {f : State n} {b : ℝ} (hf : Good b f) (x : Vec n) :
    Integrable (fun s => f (s,x)) := by
  have hb : BFn f := ⟨hf.meas,hf.bdd⟩
  refine (hb.comp (u:=fun s => (s,x)) (by fun_prop)).extInt (s:=Icc (0:ℝ) b)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne (fun t h => ?_)
  have hr := hf.supp _ h
  exact ⟨hr.1,(le_add_of_nonneg_right hr.sum).trans hr.2.2⟩

end
end MaynardTaoAnalytic.Radial

