module

public import LapSign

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

/-! Sum finite linear combinations and integrate in the total
radius. The weight in the radius will later be a square. -/
variable {η z a : ℝ} {ι : Type} [Fintype ι]
open Finset
namespace Pencil
variable (b : Pencil ι)

lemma mass_transform (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    Evaluates (fun R => fall z R*b.form (fun i j => massTerm a i j n R))
      (b.form (fun i j => massVal z a i j n)) := by
  have h := b.form_eval (F:=fun i j R => fall z R*massTerm a i j n R)
    (fun i j _ _ => mass_eval ha hz i j n)
  exact h.congr (fun R => b.form_pull (fun i j => massTerm a i j n R) (fall z R)) rfl

lemma radius_transform (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    Evaluates (fun R => R*(fall z R*b.form (fun i j => massTerm a i j n R)))
      (b.form (fun i j => radiusVal z a i j n)) := by
  have h := b.form_eval (F:=fun i j R => R*(fall z R*massTerm a i j n R))
    (fun i j _ _ => radius_eval ha hz i j n)
  refine h.congr ?_ rfl
  intro R
  rw [b.form_pull,b.form_pull]

lemma cross_transform (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    Evaluates (fun R => fall z R*b.form (fun i j => mixedTerm a i j n R))
      (b.form (fun i j => mixedVal z a i j n)) := by
  have h := b.form_eval (F:=fun i j R => fall z R*mixedTerm a i j n R)
    (fun i j hi _ => mixed_eval ha hz hi j n)
  exact h.congr (fun R => b.form_pull (fun i j => mixedTerm a i j n R) (fall z R)) rfl

def raw (z η c : ℝ) (N : ℕ) :=
  (1+log (η^2)-c-7*η) * (∑ n ∈ range (N+1),b.form (fun i j => massVal z (η^2) i j n)) -
    (∑ n ∈ range (N+1),b.form (fun i j => radiusVal z (η^2) i j n)) +
    2*(∑ n ∈ range N,b.form (fun i j => mixedVal z (η^2) i j n))

lemma raw_eval (he : 0 < η) (hz : 0 < z) (c : ℝ) (N : ℕ) :
    Evaluates (fun R => fall z R*b.pressureAt η c N R) (b.raw z η c N) := by
  have ha := pow_pos he 2
  have h₁ := Evaluates.fin (range (N+1)) (fun n _ => b.mass_transform ha hz n)
  have h₂ := Evaluates.fin (range (N+1)) (fun n _ => b.radius_transform ha hz n)
  have h₃ := Evaluates.fin (range N) (fun n _ => b.cross_transform ha hz n)
  refine (((h₁.scale (1+log (η^2)-c-7*η)).sub h₂).add (h₃.scale 2)).congr ?_ rfl
  intro R
  simp only [pressureAt,←mul_sum]
  ring
end Pencil

end
end XorOpenProblems.Laplace
