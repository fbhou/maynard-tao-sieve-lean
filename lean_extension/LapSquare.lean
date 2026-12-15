module

public import LapRaw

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

/-! A real squared exponential polynomial in the centered radius.
The sign of every coefficient is arbitrary. -/
variable {a z η c : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

def mix (w r : κ → ℝ) (F : ℝ → ℝ) :=
  ∑ i,∑ j,(w i*w j)*F (r i+r j)

def prefactor (a z : ℝ) := exp (z*offset a-1/a)

lemma mix_limit {α : Type} {l : Filter α} (w r : κ → ℝ) (hr : ∀ i,0 < r i)
    {F : α → ℝ → ℝ} {G : ℝ → ℝ}
    (h : ∀ z,0 < z → Tendsto (fun a => F a z) l (𝓝 (G z))) :
    Tendsto (fun a => mix w r (F a)) l (𝓝 (mix w r G)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h _ (add_pos (hr i) (hr j))).const_mul _

lemma mix_factor (w r : κ → ℝ) (a R S : ℝ) :
    mix w r (fun z => prefactor a z*(fall z R * S)) =
      (∑ i,w i * exp (r i*(offset a-R)))^2 * (exp (-(1/a))*S) := by
  rw [mix,sq,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : prefactor a (r i+r j)*fall (r i+r j) R =
      exp (r i*(offset a-R))*exp (r j*(offset a-R))*exp (-(1/a)) := by
    rw [prefactor,fall,←exp_add,←exp_add,←exp_add]
    congr 1;ring
  linear_combination (w i*w j*S) * h

namespace Pencil
variable (b : Pencil ι)

lemma weighted (he : 0 < η) (he' : η ≤ 1) (hc : sieveConstant ≤ c)
    (w r : κ → ℝ) (hr : ∀ i,0 < r i) (N : ℕ) :
    mix w r (fun z => prefactor (η^2) z*b.raw z η c N) ≤ 0 := by
  have h : Evaluates
      (fun R => mix w r (fun z => prefactor (η^2) z*(fall z R*b.pressureAt η c N R)))
      (mix w r (fun z => prefactor (η^2) z*b.raw z η c N)) :=
    Evaluates.fin Finset.univ fun i _ => Evaluates.fin Finset.univ fun j _ =>
      ((b.raw_eval he (add_pos (hr i) (hr j)) c N).scale _).scale _
  rw [←h.eq]
  refine integral_nonpos fun R => ?_
  rw [mix_factor]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonneg_of_nonpos
    (exp_pos _).le (b.pressure_bound he he' hc N R))

def finite (η c z : ℝ) :=
  normalizer (η^2) z*b.form (entry z (1+logTerm (η^2) z-c-7*η) (higher (η^2) z))

lemma mixed_finite (he : 0 < η) (he' : η ≤ 1) (hc : sieveConstant ≤ c)
    (w r : κ → ℝ) (hr : ∀ i,0 < r i) : mix w r (b.finite η c) ≤ 0 := by
  have h (z : ℝ) (hz : 0 < z) :
      Tendsto (fun N => prefactor (η^2) z*b.raw z η c N) atTop (𝓝 (b.finite η c z)) := by
    have ht := (b.raw_limit he hz c).const_mul (prefactor (η^2) z)
    unfold prefactor at ht ⊢
    unfold finite normalizer
    rw [show mu (η^2) z 0-1/η^2+z*offset (η^2) = z*offset (η^2)-1/η^2+mu (η^2) z 0
      by ring,exp_add]
    convert ht using 2
    ring
  exact le_of_tendsto (mix_limit w r hr (F:=fun N z => prefactor (η^2) z*b.raw z η c N) h)
    (Eventually.of_forall fun N => b.weighted he he' hc w r hr N)

end Pencil

end
end XorOpenProblems.Laplace
