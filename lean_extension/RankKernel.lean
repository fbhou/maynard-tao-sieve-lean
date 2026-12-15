module

public import MaynardTaoAnalytic.MarginalRank
public import MaynardTaoAnalytic.UpperIsolate

@[expose] public section

/-!
# Section comparison with finite auxiliary directions

The estimates in this module are independent of a particular choice of simplex
trial. The comparison and the Hilbert-space part of the compression argument
are formalized here. The input integral bounds are hypotheses. The last step
uses the real marginal-rank and upper-spectrum theorems of the existing project.
-/

namespace XorOpenProblems
open MaynardTaoAnalytic
open scoped RealInnerProductSpace
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A finite family can be supplied through its synthesis map and its transpose.
The proof also works without requiring a finite-dimensional coefficient space. -/
structure Directions (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  Y : K →ₗ[ℝ] H
  Yt : H →ₗ[ℝ] K
  dual : ∀ z a, ⟪z, Y a⟫ = ⟪Yt z, a⟫
  cost : K → ℝ
  cost_nonneg : ∀ a, 0 ≤ cost a
  g : ℝ
  cap : ℝ
  g_pos : 0 < g
  cap_pos : 0 < cap
  gram : ∀ a, ‖Y a‖ ^ 2 + g * cost a ≤ cap * ‖a‖ ^ 2

namespace Directions
variable (D : Directions H K)

/-- Residual quadratic form after the rank correction. -/
def residual (z : H) := ‖z‖ ^ 2 - ‖D.Yt z‖ ^ 2 / D.cap

theorem residual_le (z : H) : D.residual z ≤ ‖z‖ ^ 2 :=
  sub_le_self _ (div_nonneg (sq_nonneg _) D.cap_pos.le)

private lemma choose (z : H) :
    ∃ a : K, D.residual z = ‖z‖^2 - 2 * ⟪z, D.Y a⟫ + D.cap * ‖a‖^2 := by
  refine ⟨D.cap⁻¹ • D.Yt z, ?_⟩
  rw [residual, D.dual, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hc := D.cap_pos.ne'
  field_simp
  ring

theorem residual_nonneg (z : H) : 0 ≤ D.residual z := by
  obtain ⟨a, ha⟩ := D.choose z
  have he := sq_nonneg ‖z - D.Y a‖
  rw [norm_sub_sq_real] at he
  linarith only [he, ha, D.gram a, mul_nonneg D.g_pos.le (D.cost_nonneg a)]

/-- The penalty for v can be evaluated without projecting v exactly onto the
normal complement. This is the completion of squares in Lemma 1.2 of Rank. -/
theorem finite_rank_lower (r z : H) (normal : ℝ)
    (h : ∀ a, D.g * ‖r‖^2 + 2 * ⟪r, D.Y a⟫ - D.cost a ≤ normal) :
    0 ≤ D.g * (normal - 2 * ⟪r,z⟫) + D.residual z := by
  obtain ⟨a, ha⟩ := D.choose z
  have hf := sq_nonneg ‖D.g • r - (z - D.Y a)‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_sub_right, norm_sub_sq_real] at hf
  linarith only [hf, ha, D.gram a, mul_le_mul_of_nonneg_left (h a) D.g_pos.le]

private lemma young_identity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z u : V) (e : ℝ) :
    ‖(1 + e) • u - z‖ ^ 2 = e * (1+e) * ‖u‖^2 +
      (1+e) * ‖z-u‖^2 - e * ‖z‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm u z]
  ring

theorem residual_perturb (z u : H) {e : ℝ} (he : 0 < e) :
    D.residual z ≤ (1+e) * D.residual u + (1+1/e) * ‖z-u‖^2 := by
  have hi : D.residual ((1+e) • u - z) =
      e * (1+e) * D.residual u + (1+e) * D.residual (z-u) - e * D.residual z := by
    simp only [residual, map_smul, map_sub, young_identity]
    ring
  have hp := D.residual_nonneg ((1+e) • u - z)
  refine le_of_mul_le_mul_left ?_ he
  rw [mul_add, ← mul_assoc, ← mul_assoc, show e * (1 + 1 / e) = 1+e by field_simp; ring]
  linarith only [hp, hi, mul_le_mul_of_nonneg_left (D.residual_le (z-u))
    (show 0 ≤ 1+e by positivity)]


/-- The penalty can be evaluated on the auxiliary direction alone.
P represents the collection of section projections. -/
theorem penalty_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : H →ₗ[ℝ] H) (P : H →ₗ[ℝ] V) (v : K → H)
    (symm : ∀ x y, ⟪x, B y⟫ = ⟪y, B x⟫)
    (κ : ℝ) (pay : ∀ x, 0 ≤ ⟪x, B x⟫ + κ * ‖P x‖^2)
    (hY : ∀ a, D.Y a = B (v a))
    (hcost : ∀ a, ⟪v a, B (v a)⟫ + κ * ‖P (v a)‖^2 ≤ D.cost a)
    {r : H} (hr : P r = 0) {normal : ℝ}
    (hn : D.g * ‖r‖^2 + ⟪r,B r⟫ ≤ normal) (a : K) :
    D.g * ‖r‖^2 + 2 * ⟪r, D.Y a⟫ - D.cost a ≤ normal := by
  have h := pay (r - v a)
  rw [map_sub, map_sub, hr, zero_sub, norm_neg, inner_sub_left,
    inner_sub_right, inner_sub_right, symm (v a) r] at h
  rw [hY]
  linarith only [h, hn, hcost a]

/-- Scalar budget for a section comparison. The constants dK and dJ
bound the kernel error and the corrected polynomial kernel respectively. -/
structure Budget (D : Directions H K) (n : ℕ) where
  dK : ℝ
  dJ : ℝ
  dL : ℝ
  eps : ℝ
  eps_pos : 0 < eps
  ok : (1 + 1/eps)*dL^2 ≤ D.g * (n:ℝ) * (1 - dK - dJ)

/-- These are the analytic inputs for one constrained combination.
In the application z is the mixed term and u its polynomial approximation. -/
structure Comparison {n : ℕ} (D : Directions H K) (B : D.Budget n) (value : ℝ) where
  r : H
  z : H
  u : H
  normal : ℝ
  lifted : ℝ
  energy : ℝ
  nonneg : 0 ≤ energy
  identity : value = normal + lifted - 2 * ⟪r,z⟫
  coercive : ∀ a, D.g * ‖r‖^2 + 2*⟪r,D.Y a⟫ - D.cost a ≤ normal
  perturb : ‖z-u‖^2 ≤ B.dL^2 * energy
  localAndKernel : D.g * (n:ℝ) * (1 - B.dK - B.dJ) * energy +
    (1 + B.eps) * D.residual u ≤ D.g * lifted

theorem close_comparison {n : ℕ} {B : D.Budget n} {value : ℝ}
    (c : D.Comparison B value) : 0 ≤ value := by
  have h₀ := D.finite_rank_lower c.r c.z c.normal c.coercive
  have h₁ := D.residual_perturb c.z c.u B.eps_pos
  have h₂ := mul_le_mul_of_nonneg_right B.ok c.nonneg
  have hn : 0 ≤ 1 + 1 / B.eps := by
    have := B.eps_pos
    positivity
  have h₃ := mul_le_mul_of_nonneg_left c.perturb hn
  rw [c.identity]
  apply le_of_mul_le_mul_left _ D.g_pos
  linarith only [h₀, h₁, h₂, h₃, c.localAndKernel]

end Directions

/-- The two-block compression estimate. The variable R is an upper bound
on the sum of the two off-diagonal squared norms and the remaining
diagonal squared norm. The sign of the cross term is unrestricted. -/
theorem compression {a b c R r : ℝ}
    (hr : 0 ≤ r) (h : 2*b^2 + c^2 ≤ R)
    (hR : a^2 + R ≤ r^2) (x y : ℝ) :
    a*x^2 + 2*b*x*y + c*y^2 ≤ r*(x^2+y^2) := by
  have hb : b^2 ≤ (r-a)*(r-c) := by
    linarith only [h, hR, sq_nonneg (r-a-c)]
  have h₁ : a ≤ r := by
    nlinarith only [hr, h, hR, sq_nonneg c, sq_nonneg b]
  have h₂ : c ≤ r := by
    nlinarith only [hr, h, hR, sq_nonneg a, sq_nonneg b]
  rcases h₁.eq_or_lt with he|ht
  · have hz : b=0 := by
      have : b^2 ≤ 0 := by simpa [he] using hb
      nlinarith
    rw [hz, he]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith only [sq_nonneg ((r-a)*x-b*y), mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

open MaynardTaoAnalytic.Low MaynardTaoAnalytic.Gap MaynardTaoAnalytic.Relative
open Set Fock Empirical

/-- A section comparison for every constrained combination suffices for the
original real simplex operator. This is an implication. Its analytic premise
must still be established for a concrete profile in a particular dimension. -/
theorem threshold_of_comparison {n : ℕ} (D : Directions H K) (B : D.Budget (n+1))
    (data : ∀ f g : Vec (n+1) → ℝ, Low.Symmetric f → Low.Symmetric g →
      ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧
        Nonempty (D.Comparison B ((Mk_val (n+1)-1) * mass (fun x => c*f x+d*g x)
           - marginalQ (fun x => c*f x+d*g x)))) :
    spectrum ℝ (A_u (units (n+2))) ∩ Ioi (Mk_val (n+1)) = {Mk_val (n+2)} ∧
      gap n = Mk_val (n+2) - Mk_val (n+1) := by
  have hr : Rank (n+1) (Mk_val (n+1)-1) := by
    intro f g hf hg
    obtain ⟨c,d,hcd,⟨cost⟩⟩ := data f g hf hg
    exact ⟨c,d,hcd,sub_nonneg.mp (D.close_comparison cost)⟩
  exact exact_of_second ((hr.second_le (by linarith)).trans_eq (by ring))

end
end XorOpenProblems

