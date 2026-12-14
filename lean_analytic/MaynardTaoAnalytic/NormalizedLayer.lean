module

public import MaynardTaoAnalytic.NeighborCells

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Normalization and removal of the binomial weights. -/
open Finset
variable {n m : ℕ} {F : Vec m → ℝ} {t R : ℝ}

def layer (n : ℕ) (t R : ℝ) (F : Vec m → ℝ) (x : Vec n) :=
  (√(levelMass n m t R))⁻¹ * level n t R F x

lemma layer_good (hf : UnitTrial F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+n*t ≤ 1) : Regular (layer n t R F) :=
  (level_good hf.toRegular ht hR hcap).scale (by positivity)

lemma layer_norm (hf : UnitTrial F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+n*t ≤ 1) (hm : m ≤ n) : mass (layer n t R F) = 1 := by
  have h := levelMass_pos hm ht hR
  unfold layer mass
  simp_rw [mul_pow,integral_const_mul]
  rw [inv_pow,Real.sq_sqrt h.le]
  exact (congrArg ((levelMass n m t R)⁻¹ * ·) (level_norm hf ht hR hcap)).trans
    (inv_mul_cancel₀ h.ne')

lemma layer_count (hf : Regular F) (hR : 0 < R) {x : Vec n}
    (hx : layer n t R F x ≠ 0) : (univ.filter fun i => t ≤ x i).card = m :=
  level_count hf hR (right_ne_zero_of_mul hx)

theorem layer_energy (hf : UnitTrial F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+(↑(n+1:ℕ):ℝ)*t ≤ 1) (hm : m ≤ n+1) :
    R*power F ≤ form (layer (n+1) t R F) (layer (n+1) t R F) := by
  have h := levelMass_pos hm ht hR
  unfold layer
  rw [form_scale_left,form_scale_right,← mul_assoc,← sq,inv_pow,Real.sq_sqrt h.le,
    inv_mul_eq_div,le_div_iff₀ h,mul_comm]
  exact level_diagonal hf ht hR hcap

lemma binomial_cancel (hm : m+1 ≤ n) (t R : ℝ) :
    levelMass n (m+1) t R * (↑(m+1:ℕ):ℝ) * t =
      levelMass n m t R * (↑(n-m:ℕ):ℝ) * R := by
  have hc : (n.choose (m+1):ℝ) * (↑(m+1:ℕ):ℝ) =
      (n.choose m:ℝ) * (↑(n-m:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n m
  have he : t^(n-m) = t^(n-(m+1))*t := by rw [← pow_succ,show n-(m+1)+1=n-m by omega]
  unfold levelMass cellVolume
  rw [he,pow_succ R]
  linear_combination (t^(n-(m+1))*t*R^m*R)*hc

lemma binomial_sqrt (hm : m+1 ≤ n) (ht : 0 < t) (hR : 0 < R) :
    (√(levelMass n (m+1) t R))⁻¹*(√(levelMass n m t R))⁻¹ *
      levelMass n (m+1) t R * ((↑(m+1:ℕ):ℝ)*t) =
      √(((↑(n-m:ℕ):ℝ)*t*R)*(↑(m+1:ℕ):ℝ)) := by
  have hp := levelMass_pos hm ht hR
  have hp' := levelMass_pos (show m ≤ n by omega) ht hR
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,inv_pow,inv_pow,
    Real.sq_sqrt hp.le,Real.sq_sqrt hp'.le]
  field_simp
  linarith [binomial_cancel hm t R]

theorem layer_transition {F : Vec (m+1) → ℝ} {G : Vec m → ℝ}
    (hf : UnitTrial F) (hg : UnitTrial G) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+(↑(n+1:ℕ):ℝ)*t ≤ 1) (hm : m+1 ≤ n+1)
    {a : ℝ} (hangle : a * radiusNorm (marginal F) ≤ overlap F G) :
    a * √(((↑(n+1-m:ℕ):ℝ)*t*R)*power F) ≤
      form (layer (n+1) t R F) (layer (n+1) t R G) := by
  have hp := levelMass_pos hm ht hR
  have hp' := levelMass_pos (show m ≤ n+1 by omega) ht hR
  unfold layer
  rw [form_scale_left,form_scale_right,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (level_neighbor hf hg ht hR hcap) (by positivity))
  rw [← mul_assoc,← mul_assoc,binomial_sqrt hm ht hR,hf.sym.power hf.toRegular,← mul_assoc,
    Real.sqrt_mul (by positivity : 0 ≤ (↑(n+1-m:ℕ):ℝ)*t*R*(↑(m+1:ℕ):ℝ))]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hangle (Real.sqrt_nonneg _)

end
end MaynardTaoAnalytic.Rates
