module

public import LapPencil

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Expand the two quadratic expressions before taking a limit. -/
variable {n : ℕ} {a R : ℝ} {ι : Type} [Fintype ι]

lemma dot_sum (c : ι → ℝ) (F G : ι → Vec n → ℝ)
    (hf : ∀ i,Fit R (F i)) (hg : ∀ i,Fit R (G i)) :
    dot (fun X => ∑ i,c i*F i X) (fun X => ∑ i,c i*G i X) =
      ∑ i,∑ j,c i*c j*dot (F i) (G j) := by
  have he : Evaluates (fun X => ∑ i,∑ j,c i*c j*(F i X*G j X))
      (∑ i,∑ j,c i*c j*dot (F i) (G j)) :=
    Evaluates.fin Finset.univ fun i _ => Evaluates.fin Finset.univ fun j _ =>
      (Evaluates.refl ((hf i).prod (hg j).toBFn)).scale _
  refine Eq.trans ?_ he.eq
  apply integral_congr_ae
  filter_upwards with X
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

namespace Pencil
variable (b : Pencil ι)

lemma gram (ha : 0 < a) (R : ℝ) (n : ℕ) :
    mass (b.trial a R n) = b.form (fun i j => massTerm a i j n R) := by
  rw [←dot_self]
  exact dot_sum b.v (fun i => mono a (b.key i) R) (fun i => mono a (b.key i) R)
    (fun _ => mono_fit ha _ _ _) (fun _ => mono_fit ha _ _ _)

lemma cross (ha : 0 < a) (R : ℝ) (n : ℕ) :
    dot (remove (b.trial a R) n) (b.trial a R n) =
      b.form (fun i j => mixedTerm a i j n R) := by
  let F (i : ι) (X : Vec n) := √(↑(n+1:ℕ):ℝ)*marginal (mono a (b.key i) R) X
  have he : remove (b.trial a R) n = fun X => ∑ i,b.v i*F i X := by
    ext X
    rw [remove,b.marginal_trial ha,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he]
  simp only [form,mixed_eq]
  exact dot_sum b.v F (fun i => mono a (b.key i) R)
    (fun i => (mono_fit ha (b.key i) (n+1) R).marg.scale _) (fun _ => mono_fit ha _ _ _)

def trunc (a R : ℝ) (N : ℕ) : Profile :=
  fun n X => if n ≤ N then |b.trial a R n X| else 0

lemma trunc_fit (ha : 0 < a) (R : ℝ) (N n : ℕ) : Fit R (b.trunc a R N n) := by
  by_cases h : n ≤ N
  · have hv : b.trunc a R N n = fun X => |b.trial a R n X| := by ext;simp only [trunc,ite_eq_left h]
    rw [hv]
    have ht := b.fit ha R n
    obtain ⟨C,hC,hb⟩ := ht.bounded
    exact ⟨⟨(by have := ht.meas;fun_prop),C,hC,fun X => by rw [abs_abs];exact hb X⟩,
      fun X hx => ht.supp X (abs_ne_zero.mp hx)⟩
  rw [show b.trunc a R N n = fun _ => 0 by ext;simp [trunc,h]]
  exact (Test.zero _ _).toFit

lemma trunc_valid (ha : 0 < a) (hr : 0 < R) (N : ℕ) :
    Sectors a R (b.trunc a R N) := by
  refine ⟨ha,hr,fun j => ⟨b.trunc_fit ha R N j,?_,?_⟩,?_⟩
  · intro X σ
    simp only [trunc,b.sym a R j X σ]
  · intro X; unfold trunc;split <;> simp [abs_nonneg]
  intro j X h
  by_cases hj : j ≤ N
  · rw [trunc,ite_eq_left hj] at h
    exact (b.valid ha (abs_ne_zero.mp h)).2.1
  exact (h (ite_eq_right hj)).elim
end Pencil

end
end XorOpenProblems.Laplace
