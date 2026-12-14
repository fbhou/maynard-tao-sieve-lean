module

public import MaynardTaoAnalytic.RelativeAsymptotics
public import MaynardTaoAnalytic.RadiusCalculus

@[expose] public section

namespace MaynardTaoAnalytic.Radial
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Weighted variational comparison on the positive cone. We integrate
on rays for the upper bound and along the slack for the lower bound. -/
open Set
variable {n : ℕ} {b : ℝ} {f g : State n}

lemma weighted_upper {f : State (n+1)} (hf : Good b f) (u : Fin (n+1) → ℝ) :
    ∑ i,u i*pair f (K i f) ≤ M_var u * pair f (R f) := by
  simp_rw [pair_radius hf (hf.K _),← integral_const_mul]
  have h (i) (_ : i ∈ Finset.univ) := (pair_radius_int hf (hf.K i)).const_mul (u i)
  rw [← integral_finsetSum _ h,pair_radius hf hf.R,← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum _ h)
    ((pair_radius_int hf hf.R).const_mul _) measurableSet_Ioi (fun t ht => ?_)
  change 0 < t at ht
  simp only [hf.K_sec _ ht,hf.R_sec,inner_smul_right,real_inner_self_eq_norm_sq,inner_A_op_self]
  have h₁ := inner_A_u_le_M_var u (hf.sec t)
  rw [inner_A_u_self] at h₁
  have hh := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ t^(n+1)*t)
  rw [Finset.mul_sum] at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  exact Finset.sum_congr rfl fun _ _ => by ring

def sectionPair (f g : State n) (x : Vec n) := ∫ s,f (s,x)*g (s,x)

lemma pair_int (hf : Good b f) (hg : Good b g) :
    Integrable (fun p : ℝ × Vec n => f p*g p) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod];exact (hf.mul hg).int

lemma pair_by_slack (hf : Good b f) (hg : Good b g) :
    pair f g = ∫ x,sectionPair f g x := by
  rw [pair,Measure.volume_eq_prod];exact integral_prod_symm _ (pair_int hf hg)

lemma sectionPair_int (hf : Good b f) (hg : Good b g) :
    Integrable (sectionPair f g) := (pair_int hf hg).integral_prod_right

lemma bound_by_sections {f : State (n+1)} (hf : Good b f) (u : Fin (n+1) → ℝ)
    (hp : 0 < pair f (R f)) (T : ℝ)
    (h : ∀ x,T*sectionPair f (R f) x ≤ ∑ i,u i*sectionPair f (K i f) x) :
    T ≤ M_var u := by
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (weighted_upper hf u)
  simp_rw [pair_by_slack hf hf.R,pair_by_slack hf (hf.K _),← integral_const_mul]
  have hi (i) (_ : i ∈ Finset.univ) := (sectionPair_int hf (hf.K i)).const_mul (u i)
  rw [← integral_finsetSum _ hi]
  exact integral_mono ((sectionPair_int hf hf.R).const_mul _) (integrable_finsetSum _ hi) h

end
end MaynardTaoAnalytic.Radial

