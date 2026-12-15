module

public import LapPair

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

/-! Apply the profile bound pointwise to a finite sector truncation.
Taking absolute values only increases the coupling. -/
variable {a η R c : ℝ} {ι : Type} [Fintype ι]
open Finset
namespace Pencil
variable (b : Pencil ι)

lemma trunc_off (a R : ℝ) {N j : ℕ} (h : N < j) :
    b.trunc a R N j = fun _ => 0 := by ext;simp [trunc,h.not_ge]

lemma band_mass (ha : 0 < a) (R : ℝ) (N : ℕ) :
    size (b.trunc a R N) = ∑ j ∈ range (N+1),b.form (fun i l => massTerm a i l j R) := by
  have h : size (b.trunc a R N) = ∑ j ∈ range (N+1),mass (b.trunc a R N j) := by
    refine tsum_eq_sum fun j hj => ?_
    simp [mass,b.trunc_off a R (show N < j by rw [Finset.mem_range] at hj;omega)]
  rw [h]
  refine sum_congr rfl fun j hj => Eq.trans ?_ (b.gram ha R j)
  simp only [mass,trunc,ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),sq_abs]

lemma cross_pos (ha : 0 < a) (R : ℝ) {N j : ℕ} (hj : j < N) :
    b.form (fun i l => mixedTerm a i l j R) ≤
      dot (b.trunc a R N j) (remove (b.trunc a R N) j) := by
  rw [←b.cross ha R j,dot_comm]
  have h := b.fit ha R
  have g := b.trunc_fit ha R N
  have hm : Fit R (remove (b.trial a R) j) := (h (j+1)).marg.scale _
  have ht : Fit R (remove (b.trunc a R N) j) := (g (j+1)).marg.scale _
  refine integral_mono ((h j).prod hm.toBFn) ((g j).prod ht.toBFn) (fun X => ?_)

  have hi : |marginal (b.trial a R (j+1)) X| ≤ marginal (b.trunc a R N (j+1)) X := by
    simp only [marginal,row,slice,trunc,ite_eq_left (show j+1 ≤ N from hj)]
    exact abs_integral_le_integral_abs
  rw [remove,remove,show b.trunc a R N j X = |b.trial a R j X| from ite_eq_left hj.le]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (sqrt_nonneg _)) (abs_nonneg _)

lemma band_cross (ha : 0 < a) (R : ℝ) (N : ℕ) :
    (∑ j ∈ range N,b.form (fun i l => mixedTerm a i l j R)) ≤
      Ladder.prod (b.trunc a R N) (remove (b.trunc a R N)) := by
  refine le_trans (sum_le_sum (s:=range N) fun j hj =>
    b.cross_pos ha R (N:=N) (j:=j) (Finset.mem_range.mp hj)) (le_of_eq ?_)
  symm
  refine tsum_eq_sum fun j hj => ?_
  have ht : N < j+1 := by rw [Finset.mem_range] at hj;omega
  simp [dot,remove,b.trunc_off a R ht,marginal,row,slice]

def pressureAt (η c : ℝ) (N : ℕ) (R : ℝ) :=
  (1+log (η^2)-c-7*η-R)*(∑ j ∈ range (N+1),b.form (fun i l => massTerm (η^2) i l j R))+
    2*(∑ j ∈ range N,b.form (fun i l => mixedTerm (η^2) i l j R))

theorem pressure_bound (he : 0 < η) (he' : η ≤ 1) (hc : sieveConstant ≤ c)
    (N : ℕ) (R : ℝ) : b.pressureAt η c N R ≤ 0 := by
  have ha := pow_pos he 2
  have hp := b.band_cross ha R N
  rw [pressureAt,←b.band_mass ha]
  obtain h|h := le_or_gt R 0
  · have hz (j : ℕ) : b.trunc (η^2) R N j = fun _ => 0 := by
      ext X
      have hh : b.trial (η^2) R j X = 0 := not_ne_iff.mp fun hx => h.not_gt (b.valid ha hx).2.2
      simp [trunc,hh]
    have ht : size (b.trunc (η^2) R N) = 0 := by simp [size,hz,mass]
    have hd : Ladder.prod (b.trunc (η^2) R N) (remove (b.trunc (η^2) R N)) = 0 :=
      by simp [Ladder.prod,dot,hz]
    rw [hd] at hp
    rw [ht,mul_zero]
    linarith only [hp]
  have hs := b.trunc_valid ha h N
  have hh := pressure hs he he'
  linarith only [hp,hh,mul_le_mul_of_nonneg_right hc (Ladder.size_nn (b.trunc (η^2) R N))]
end Pencil

end
end XorOpenProblems.Laplace
