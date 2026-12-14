module

public import MaynardTaoAnalytic.TensorLoss

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The projection onto all coordinate factors has rank one. -/
open Relative Finset
variable {n : ℕ} {f : Vec (n+1) → ℝ} {z : ℝ → ℝ}

def tensor (z : ℝ → ℝ) (x : Vec n) := ∏ i,z (x i)

lemma prod_bdd {α : Type} [MeasurableSpace α] {ι : Type} (S : Finset ι)
    {u : ι → α → ℝ} (hu : ∀ i,BFn (u i)) :
    BFn (fun x => ∏ i ∈ S,u i x) := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (BFn.const (α:=α) 1)
  | @insert i S hi ih => simp only [prod_insert hi];exact (hu i).mul ih

lemma tensor_bdd (hz : BFn z) (n : ℕ) : BFn (tensor (n:=n) z) :=
  prod_bdd _ (u:=fun (i : Fin n) (x : Vec n) => z (x i)) (fun i => hz.comp (measurable_pi_apply i))

lemma tensor_fixed (h : size z = 1) (i : Fin n) :
    project z i (tensor z) = tensor (n:=n) z := by
  ext x
  let C := ∏ j ∈ univ.erase i,z (x j)
  have he (t) : tensor z (Function.update x i t) = z t*C := by
    rw [tensor,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [project,coefficient]
  simp_rw [he,← mul_assoc,← sq,integral_mul_const]
  change z (x i)*(size z*C) = _
  rw [h,one_mul];exact mul_prod_erase univ (fun j => z (x j)) (mem_univ i)

lemma fixed_rank (hf : ∀ i,project z i f = f) (x y : Vec (n+1)) :
    f x*tensor z y = f y*tensor z x := by
  let v := fun S : Finset (Fin (n+1)) => fun j => if j ∈ S then y j else x j
  have hs (S : Finset (Fin (n+1))) :
      f x*(∏ j ∈ S,z (y j)) = f (v S)*(∏ j ∈ S,z (x j)) := by
    induction S using Finset.induction_on with
    | empty => simp [v]
    | @insert i S hi ih =>
      have he : v (insert i S) = Function.update (v S) i (y i) := by
        ext j;by_cases h : j = i
        · subst j;simp [v]
        simp [v,h]
      have hc : f (v S)*z (y i) = f (v (insert i S))*z (x i) := by
        rw [← hf i,he,proj_update,project]
        have hz : v S i = x i := by simp [v,hi]
        rw [hz];ring
      rw [prod_insert hi,prod_insert hi,mul_left_comm (f x),ih,mul_left_comm (f (v _)) (z _)]
      linarith only [congrArg (· * ∏ j ∈ S,z (x j)) hc]
  simpa only [v,mem_univ,↓reduceIte,tensor] using hs univ

lemma cube_fixed_zero (h : size z = 1) (hf : ∀ i,project z i f = f)
    (h₀ : cube (fun x => f x*tensor z x) = 0) : square f = 0 := by
  obtain ⟨t,ht⟩ : ∃ t,z t ≠ 0 := by
    by_contra! he
    simp [size,total1,he] at h
  let y := fun _ : Fin (n+1) => t
  have hy : tensor z y ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => ht
  have he : (fun x => f x^2) = fun x => (f y/tensor z y)*(f x*tensor z x) := by
    ext x
    have hh := fixed_rank hf x y
    field_simp
    linarith only [congrArg (f x * ·) hh]
  rw [square,he,cube_scal,h₀,mul_zero]

theorem tensor_bound (hz : BFn z) (h : size z = 1) (hf : BFn f)
    (h₀ : cube (fun x => f x*tensor z x) = 0) :
    ∑ i,cube (fun x => coefficient z i f x^2) ≤ (n:ℝ)*square f := by
  obtain ⟨g,_,h₁,_,h₂,h₃⟩ := successive hz h hf univ
  have h₄ := cube_fixed_zero h (fun i => h₁ i (mem_univ _))
    ((h₂ (tensor z) (tensor_bdd hz _) (tensor_fixed h)).trans h₀)
  simp only [h₄,zero_add,fun i => loss_eq hz h i hf,fun i => proj_square hz h i hf,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h₃
  linarith

end
end MaynardTaoAnalytic.Low

