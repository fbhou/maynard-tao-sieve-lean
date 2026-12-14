module

public import MaynardTaoAnalytic.FiberTests

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The joint size W = slack² + sum of squares. Transferring a
coordinate to the slack gives a fiberwise constant between W and 2W. -/
open Finset
variable {n : ℕ} {x : Vec n}

def slack (x : Vec n) := 1-∑ j,x j
def z (x : Vec n) := ∑ j,x j^2
def W (x : Vec n) := slack x ^ 2 + z x
def erase (i : Fin n) (x : Vec n) : Vec n := Function.update x i 0
def len (i : Fin n) (x : Vec n) := slack (erase i x)
def Ws (i : Fin n) (x : Vec n) := W (erase i x)

lemma coord_test (i : Fin n) : Test (fun x : Vec n => x i) :=
  ⟨measurable_pi_apply _,fun _ hx => simplex_subset_unitCube _ hx i trivial⟩

lemma slack_test : Test (@slack n) := by
  refine ⟨by unfold slack;fun_prop,fun x hx => ?_⟩
  exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ (sum_nonneg fun i _ => hx.1 i)⟩

lemma z_le (hx : x ∈ simplex n) : z x ≤ ∑ j,x j := by
  apply sum_le_sum
  intro i _
  obtain ⟨h₁,h₂⟩ := (coord_test i).range x hx
  rw [sq];exact mul_le_of_le_one_right h₁ h₂

lemma z_test : Test (@z n) := by
  refine ⟨by unfold z;fun_prop,fun x hx => ?_⟩
  exact ⟨sum_nonneg fun _ _ => sq_nonneg _,(z_le hx).trans hx.2⟩

lemma W_test : Test (@W n) := by
  refine ⟨by unfold W z slack;fun_prop,fun x hx => ⟨add_nonneg (sq_nonneg _)
    (z_test.range x hx).1,?_⟩⟩
  obtain ⟨h₁,h₂⟩ := slack_test.range x hx
  have h : slack x^2 ≤ slack x := by rw [sq];exact mul_le_of_le_one_left h₁ h₂
  unfold slack at h
  unfold W slack;linarith [z_le hx]

lemma coord_sq (i : Fin n) (x : Vec n) : x i ^ 2 ≤ z x :=
  single_le_sum (f:=fun j => x j^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma sq_slack (x : Vec n) : slack x ^ 2 ≤ W x := le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
lemma z_W (x : Vec n) : z x ≤ W x := le_add_of_nonneg_left (sq_nonneg _)

lemma erase_mem (i : Fin n) (hx : x ∈ simplex n) : erase i x ∈ simplex n := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j;simp [erase]
    · simpa [erase,h] using hx.1 j
  refine le_trans (sum_le_sum (g:=x) fun j _ => ?_) hx.2
  by_cases h : j = i
  · subst j;simpa [erase] using hx.1 i
  simp [erase,h]

lemma erase_meas (i : Fin n) : Measurable (erase i) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst j;simp only [erase,Function.update_self];exact measurable_const
  simp only [erase,Function.update_of_ne h];exact measurable_pi_apply _

lemma Ws_test (i : Fin n) : Test (Ws i) :=
  ⟨W_test.meas.comp (erase_meas _),fun _ hx => W_test.range _ (erase_mem i hx)⟩

lemma len_test (i : Fin n) : Test (len i) :=
  ⟨slack_test.meas.comp (erase_meas _),fun _ hx => slack_test.range _ (erase_mem i hx)⟩

lemma len_fixed (i : Fin (n+1)) : Fixed i (len i) := by
  intro x t;simp [len,erase]

lemma Ws_fixed (i : Fin (n+1)) : Fixed i (Ws i) := by
  intro x t;simp [Ws,erase]

lemma erase_sum (i : Fin n) (x : Vec n) (p : ℕ) :
    ∑ j,(erase i x j)^(p+1) = (∑ j,x j^(p+1))-x i^(p+1) := by
  have h : ∑ j ∈ univ.erase i,(erase i x j)^(p+1) = ∑ j ∈ univ.erase i,x j^(p+1) :=
    sum_congr rfl fun j hj => by rw [erase,Function.update_of_ne (mem_erase.mp hj).1]
  rw [← sum_erase_add _ _ (mem_univ i),h,erase,Function.update_self,zero_pow (by omega),add_zero]
  exact sum_erase_eq_sub (mem_univ _)

lemma len_eq (i : Fin n) (x : Vec n) : len i x = slack x + x i := by
  have he := erase_sum i x 0
  simp only [zero_add,pow_one] at he
  rw [len,slack,he,slack];ring

lemma Ws_eq (i : Fin n) (x : Vec n) : Ws i x = W x + 2*slack x*x i := by
  change len i x ^2 + z (erase i x) = _
  rw [len_eq,z,erase_sum i x 1,W,z];ring

lemma Ws_compare (i : Fin n) (hx : x ∈ simplex n) : W x ≤ Ws i x ∧ Ws i x ≤ 2*W x := by
  rw [Ws_eq,W]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (slack_test.range x hx).1) (hx.1 i))
  · linarith [sq_nonneg (slack x-x i), coord_sq i x]

end
end MaynardTaoAnalytic.Moments
