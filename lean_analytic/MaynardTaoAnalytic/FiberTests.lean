module

public import MaynardTaoAnalytic.SimplexTests

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Testing an eigenvector equation and localizing by a multiplier.
Only the reference multiplier must be constant on a given fiber. -/
open Finset
variable {n : ℕ} {u : Fin (n+1) → ℝ} {h k : Vec (n+1) → ℝ}
  {f g : L2Simplex (n+1)} {q : ℝ}

def Fixed (i : Fin (n+1)) (h : Vec (n+1) → ℝ) :=
  ∀ x : Vec (n+1),∀ t : ℝ,h (Function.update x i t) = h x

lemma Fixed.sqrt {i : Fin (n+1)} (hh : Fixed i h) : Fixed i (fun x => √(h x)) :=
  fun x t => congrArg Real.sqrt (hh x t)

lemma Fixed.pow {i : Fin (n+1)} (hh : Fixed i h) (p : ℕ) :
    Fixed i (fun x => h x ^ p) := fun x t => congrArg (· ^ p) (hh x t)

lemma Test.comm (hh : Test h) {i : Fin (n+1)} (hc : Fixed i h) (f : L2Simplex (n+1)) :
    A_op i (hh.act f) = hh.act (A_op i f) := by
  apply Lp.ext
  filter_upwards [A_op_ae_eq i (hh.act f),A_raw_ae_congr i (hh.ae f),
    hh.ae (A_op i f),A_op_ae_eq i f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  unfold A_raw T_op
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have he : i.insertNth (α:=fun _ => ℝ) s (fun j => x (i.succAbove j)) =
      Function.update x i s := Fin.insertNth_removeNth i s x
  unfold onSimplex
  simp only [he]
  by_cases hm : Function.update x i s ∈ simplex (n+1) <;> simp [hm,hc x s]

lemma test_eq (he : A_u u f = q • f) (hh : Test h) :
    (∑ i,u i * mix f (A_op i f) h) = q * E f h := by
  have h' : ⟪hh.act f,A_u u f⟫ = q * E f h := by rw [he,inner_smul_right,hh.diag]
  simp only [A_u,sum_apply,smul_apply,inner_sum,inner_smul_right] at h'
  simpa only [hh.pair] using h'

lemma test_pair_fixed {i : Fin (n+1)} (hh : Test h) (hk : Test k) (hc : Fixed i k)
    (f : L2Simplex (n+1)) :
    ⟪hh.act f,A_op i (hk.act f)⟫ = mix f (A_op i f) (fun x => h x*k x) := by
  rw [hk.comm hc,L2.inner_def,mix]
  apply integral_congr_ae
  filter_upwards [hh.ae f,hk.ae (A_op i f)] with x hx hy
  rw [Real.inner_apply,hx,hy];ring

lemma test_diag_fixed {i : Fin (n+1)} (hh : Test h) (hc : Fixed i h)
    (f : L2Simplex (n+1)) : J_func i (hh.sqrt.act f) = mix f (A_op i f) h := by
  rw [← inner_A_op_self,hh.sqrt.comm hc.sqrt,hh.sqrt_pair]

lemma test_localize {i : Fin (n+1)} (hh : Test h) (hk : Test k) (hc : Fixed i k)
    {v : Vec (n+1) → ℝ} (hv : Test v) {B : ℝ}
    (hb : ∀ x ∈ simplex (n+1), (h x-k x)^2 ≤ B*v x) (f : L2Simplex (n+1)) :
    mix f (A_op i f) (fun x => h x^2) - J_func i (hh.act f) ≤ B * ab f (A_op i f) v := by
  let g := A_op i f
  have h0 : 0 ≤ ⟪hh.act f-hk.act f,A_op i (hh.act f-hk.act f)⟫ := by
    rw [inner_A_op_self];exact integral_nonneg fun _ => sq_nonneg _
  have he : ⟪hk.act f,A_op i (hh.act f)⟫ = ⟪hh.act f,A_op i (hk.act f)⟫ := by
    rw [real_inner_comm]; exact A_op_isSymmetric _ _ _
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,he,inner_A_op_self,
    test_pair_fixed hh hk hc,test_pair_fixed hk hk hc] at h0
  have hle : mix f g (fun x => h x^2) - 2*mix f g (fun x => h x*k x) +
      mix f g (fun x => k x*k x) ≤ B*ab f g v := by
    have h₁ := (hh.pow 2).mix_int f g
    have h₂ := (hh.mul hk).mix_int f g
    have h₃ := (hk.mul hk).mix_int f g
    have hu : Integrable (fun x => h x^2 * (f x*g x) - 2 * (h x*k x*(f x*g x))) (μSimplex (n+1)) :=
      h₁.sub (h₂.const_mul _)
    unfold mix ab
    rw [← integral_const_mul,← integral_const_mul,← integral_sub h₁ (h₂.const_mul _),
      ← integral_add hu h₃]
    refine integral_mono_ae (hu.add h₃) ((hv.ab_int f g).const_mul _) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    linarith [mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg (f x*g x)),
      mul_le_mul_of_nonneg_left (le_abs_self (f x*g x)) (sq_nonneg (h x-k x))]
  unfold g at hle
  linarith

lemma eigen_localize (he : A_u u f = q • f) (hu : ∀ i,0 ≤ u i)
    (hh : Test h) {v : Fin (n+1) → Vec (n+1) → ℝ}
    (hv : ∀ i,Test (v i)) {B : ℝ}
    (hb : ∀ i,∃ k, Test k ∧ Fixed i k ∧
      ∀ x ∈ simplex (n+1), (h x-k x)^2 ≤ B*v i x) :
    q * E f (fun x => h x^2) - ⟪hh.act f,A_u u (hh.act f)⟫ ≤
      B * ∑ i,u i * ab f (A_op i f) (v i) := by
  rw [← test_eq he (hh.pow 2),inner_A_u_self,← sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨_,hk,hc,hd⟩ := hb i
  rw [← mul_sub,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (test_localize hh hk hc (hv i) hd f) (hu i)

end
end MaynardTaoAnalytic.Moments
