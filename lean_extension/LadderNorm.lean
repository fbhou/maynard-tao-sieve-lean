module

public import LadderSeed
public import MaynardTaoAnalytic.LightLog

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Algebra and operator bounds for finite hard profiles. -/
open Finset
variable {n : ℕ} {a R d : ℝ} {U V : Profile}

lemma combo_mass {F G : Vec n → ℝ} (hf : Fit R F) (hg : Fit R G) (d : ℝ) :
    mass (fun x => d*F x + G x) = d^2 * mass F + 2*d * dot F G + mass G := by
  unfold mass dot
  have hi := hf.square.const_mul (d^2)
  have hj := (hf.prod hg.toBFn).const_mul (2*d)
  simp only [show ∀ x,(d*F x+G x)^2 = d^2*F x^2+2*d*(F x*G x)+G x^2 by intro x;ring]
  have hz : Integrable (fun x => d^2*F x^2+2*d*(F x*G x)) := hi.add hj
  rw [integral_add hz hg.square,integral_add hi hj,integral_const_mul,
    integral_const_mul]

lemma size_along (hu : Sectors a R U) (hv : Sectors a R V) (d : ℝ) :
    size (along d U V) = d^2*size U + 2*d*prod U V + size V := by
  obtain ⟨m,hm⟩ := hu.limit
  have he : size (along d U V) = ∑ j ∈ range m,mass (along d U V j) := by
    refine tsum_eq_sum fun j hj => ?_
    simp [mass,along,hu.upper hm j hj,hv.upper hm j hj]
  rw [he,hu.size_range hm,hv.size_range hm,hu.prod_range hm,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ => combo_mass (hu.level j).toFit (hv.level j).toFit _

lemma prod_nn (hu : Sectors a R U) (hv : Sectors a R V) : 0 ≤ prod U V :=
  tsum_nonneg fun j => integral_nonneg fun X => mul_nonneg ((hu.level j).pos X) ((hv.level j).pos X)

lemma prod_square (hu : Sectors a R U) (hv : Sectors a R V) (hs : size U = 1) :
    prod U V ^ 2 ≤ size V := by
  have h := size_nn (along (-prod U V) U V)
  rw [size_along hu hv,hs] at h
  linarith only [h]

lemma remove_mass (U : Profile) (j : ℕ) :
    mass (remove U j) = (↑(j+1:ℕ):ℝ)*mass (marginal (U (j+1))) := by
  unfold remove
  rw [mass_scale,sq_sqrt (by positivity)]

lemma universal_top {n : ℕ} (hn : 1 ≤ n) : Mk_val n ≤ log n+1 := by
  have h := Relative.base_log (by norm_num : 1 ≤ 1) hn
  rw [show Mk_val 1 = 1 from M1_eq_one,Nat.cast_one,log_one] at h
  linarith only [h]

lemma remove_estimate (hu : Sectors a R U) (hs : size U = 1) {K : ℝ}
    (hk : 0 ≤ K) (hr : log R - log a + 1 ≤ K) :
    size (remove U) ≤ R*K := by
  obtain ⟨m,hm⟩ := hu.limit
  have h (j : ℕ) : mass (remove U j) ≤ R*K*mass (U (j+1)) := by
    rw [remove_mass]
    refine ((hu.level _).bound hu.radius).trans ?_
    by_cases hz : U (j+1) = fun _ => 0
    · simp [hz,mass]
    obtain ⟨X,hX⟩ := Function.ne_iff.mp hz
    have hx := (le_div_iff₀ hu.cutoff).mpr (hu.count hX)
    have hh := Real.log_le_log (by positivity) hx
    rw [log_div hu.radius.ne' hu.cutoff.ne'] at hh
    have he : Mk_val (j+1) ≤ K := by
      linarith only [hr,hh,universal_top (Nat.succ_pos j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hu.radius.le) (mass_pos _)
  rw [hu.del.size_range hm]
  refine (sum_le_sum (s:=range m) fun j _ => h j).trans ?_
  rw [←Finset.mul_sum]
  refine mul_le_of_le_one_right (mul_nonneg hu.radius.le hk) ?_
  have hv := size_partial hu (m+1)
  rw [sum_range_succ',hs] at hv
  exact (le_add_of_nonneg_right (mass_pos (U 0))).trans hv

end
end XorOpenProblems.Ladder
