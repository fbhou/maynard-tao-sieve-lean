module

public import LapTotals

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

/-! For nonnegative sums of exponentials in the radius, the entire
family of sector comparisons can now be integrated term by term. -/

variable {a z η : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
open Finset

def entry (z c : ℝ) (h : ℕ → ℝ) (i j : Key) :=
  c*gramEntry z h i j-radiusEntry z h i j+2*edgeEntry z h i j

namespace Pencil
variable (b : Pencil ι)

lemma form_hasSum {f : Key → Key → ℕ → ℝ} {g : Key → Key → ℝ}
    (h : ∀ i j : Key,i.2 ≤ 1 → j.2 ≤ 1 → HasSum (f i j) (g i j)) :
    HasSum (fun n => b.form (fun i j => f i j n)) (b.form g) :=
  hasSum_sum (fun i _ => hasSum_sum fun j _ =>
    (h _ _ (b.order i) (b.order j)).mul_left _)

lemma form_add (f g : Key → Key → ℝ) :
    b.form (fun i j => f i j+g i j) = b.form f+b.form g := by
  simp only [form,mul_add,Finset.sum_add_distrib]

lemma form_sub (f g : Key → Key → ℝ) :
    b.form (fun i j => f i j-g i j) = b.form f-b.form g := by
  simp only [form,mul_sub,Finset.sum_sub_distrib]

lemma form_right (f : Key → Key → ℝ) (c : ℝ) :
    b.form (fun i j => f i j*c) = b.form f*c := by
  simp only [form,Finset.sum_mul,mul_assoc]

lemma raw_limit (he : 0 < η) (hz : 0 < z) (c : ℝ) :
    Tendsto (b.raw z η c) atTop
      (𝓝 (b.form (entry z (1+logTerm (η^2) z-c-7*η) (higher (η^2) z)) *
        exp (mu (η^2) z 0))) := by
  let a := η^2
  have ha := pow_pos he 2
  have hm := b.form_hasSum (f:=massVal z a)
    (fun _ _ hi hj => mass_sum ha hz hi hj)
  have hr := b.form_hasSum (f:=radiusVal z a)
    (fun _ _ hi hj => radius_sum ha hz hi hj)
  have hv := b.form_hasSum (f:=mixedVal z a)
    (fun _ _ hi hj => edge_total ha hz hi hj)
  have h₀ := (hm.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    (1+log a-c-7*η)
  have h₁ := hr.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h := (h₀.sub h₁).add (hv.tendsto_sum_nat.const_mul 2)
  change Tendsto _ _ (𝓝 (b.form (entry z (1+logTerm a z-c-7*η) (higher a z))*_))
  have hq : b.form (entry z (1+logTerm a z-c-7*η) (higher a z)) =
      (1+logTerm a z-c-7*η)*b.form (gramEntry z (higher a z))-
        b.form (radiusEntry z (higher a z))+2*b.form (edgeEntry z (higher a z)) := by
    unfold entry
    rw [b.form_add,b.form_sub,b.form_pull,b.form_pull]
  rw [hq]
  simp only [b.form_right,b.form_add,b.form_pull] at h
  unfold logTerm
  change Tendsto (b.raw z η c) atTop (𝓝 _) at h
  convert h using 2
  ring

end Pencil

end
end XorOpenProblems.Laplace
