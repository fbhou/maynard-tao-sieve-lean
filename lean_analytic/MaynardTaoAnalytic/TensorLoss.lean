module

public import MaynardTaoAnalytic.TensorProjection

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Successive projection costs are bounded by the sum of the
individual losses. -/
open Set Relative Finset
variable {n : ℕ} {f g : Vec (n+1) → ℝ} {z : ℝ → ℝ}

def loss (z : ℝ → ℝ) (i : Fin (n+1)) (f : Vec (n+1) → ℝ) :=
  square (fun x => f x-project z i f x)

lemma square_nonneg {n : ℕ} (f : Vec n → ℝ) : 0 ≤ square f :=
  integral_nonneg fun _ => sq_nonneg _

lemma loss_eq (hz : BFn z) (h : size z = 1) (i : Fin (n+1)) (hf : BFn f) :
    loss z i f = square f - square (project z i f) := by
  have he : (fun x => (f x-project z i f x)^2) =
      fun x => (f x^2 - 2*(f x*project z i f x))+project z i f x ^2 := by ext;ring
  have hp := proj_bdd hz i hf
  rw [loss,square,he,cube_add (hf.sq.sub ((BFn.const _).mul (hf.mul hp))) hp.sq,
    cube_sub hf.sq ((BFn.const _).mul (hf.mul hp)),cube_scal,proj_pair hz i hf hf]
  change square f-2*cube (fun x => coefficient z i f x * coefficient z i f x)+
    square (project z i f) = _
  simp only [proj_square hz h i hf,← sq];ring

lemma square_proj (hz : BFn z) (h : size z = 1) (i : Fin (n+1)) (hf : BFn f) :
    square (project z i f) ≤ square f := by
  rw [← sub_nonneg,← loss_eq hz h i hf];exact square_nonneg _

lemma loss_proj (hz : BFn z) (h : size z = 1) (i j : Fin (n+1)) (hf : BFn f) :
    loss z j (project z i f) ≤ loss z j f := by
  unfold loss
  have he : (fun x => project z i f x-project z j (project z i f) x) =
      project z i (fun x => f x-project z j f x) := by
    rw [proj_sub hz i hf (proj_bdd hz j hf),proj_comm hz j i hf]
  rw [he];exact square_proj hz h i (hf.sub (proj_bdd hz j hf))

lemma proj_pair_sym (hz : BFn z) (i : Fin (n+1)) (hf : BFn f) (hg : BFn g) :
    cube (fun x => project z i f x*g x) = cube (fun x => f x*project z i g x) := by
  simp_rw [mul_comm (project z i f _)]
  rw [proj_pair hz i hg hf,proj_pair hz i hf hg]
  exact cube_congr fun x _ => mul_comm _ _

lemma successive (hz : BFn z) (h : size z = 1) (hf : BFn f) (S : Finset (Fin (n+1))) :
    ∃ g,BFn g ∧ (∀ i ∈ S,project z i g = g) ∧ (∀ i,loss z i g ≤ loss z i f) ∧
      (∀ m : Vec (n+1) → ℝ,BFn m → (∀ i,project z i m = m) →
        cube (fun x => g x*m x) = cube (fun x => f x*m x)) ∧
      square f ≤ square g+∑ i ∈ S,loss z i f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp,fun _ => le_rfl,fun _ _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,h₁,h₂,h₃,h₄⟩ := ih
    refine ⟨project z i g,proj_bdd hz i hg,?_,fun j =>
      (loss_proj hz h i j hg).trans (h₂ j),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h'|h'
      · subst j;exact proj_idem h _ _
      rw [proj_comm hz j i hg,h₁ _ h']
    · intro m hm hm'
      rw [proj_pair_sym hz i hg hm,hm',h₃ m hm hm']
    · rw [sum_insert hi]
      linarith [loss_eq hz h i hg,h₂ i]

end
end MaynardTaoAnalytic.Low

