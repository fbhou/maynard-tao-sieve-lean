module

public import DualScore

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A trial suppressing the marginal error while retaining the
one-term energy gain on the larger simplex. -/
variable {n : ℕ} {B ε : ℝ}
def trial (B : ℝ) (u : Wave n) := (amplitude B n)⁻¹ • raised B u

lemma trial_fit (s : Large B n) (u : Wave n) : Fit 1 (trial B u) :=
  (raised_fit s u).scale _

lemma trial_distance (s : Large B n) (u : Wave n) :
    ‖vector (marginal (trial B u))-vector u.raw‖^2 = distance B u / amplitude B n^2 := by
  have h : marginal (trial B u) = (amplitude B n)⁻¹ • marginal (raised B u) := by
    ext X
    simp only [marginal,trial,row,slice,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [h,vector_scale (raised_fit s u).marg,Wave.raw,vector_ext,distance,
    ←show u.vec=toL2 u.f from rfl,
    show (amplitude B n)⁻¹ • vector (marginal (raised B u))-u.vec =
      (amplitude B n)⁻¹ • (vector (marginal (raised B u))-amplitude B n • u.vec)
      by rw [smul_sub,inv_smul_smul₀ (amplitude_pos s).ne'],
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv,mul_comm]

lemma trial_cost (s : Large B n) (u : Wave n) (m : ℝ) :
    mid n*formVal m (vector (trial B u)) (vector (trial B u)) =
      (↑(n+4:ℕ):ℝ)*formVal m (larger B u) (larger B u)/amplitude B n^2 := by
  rw [trial,vector_scale (raised_fit s u),raised_vec s,←mult_sq n]
  simp only [formVal,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

def totalLoss (B : ℝ) (u v : ∀ n,Wave n) (n : ℕ) :=
  (((↑(n+4:ℕ):ℝ)/dim n)*errE B (u n) (v n)+rem B v n+leakage B (v n))/amplitude B n^2

lemma trial_value (s : Large B n) (u v : ∀ n,Wave n) (hp : TopPair (u n) (v n)) :
    mid n*(1-score (mid n+shiftLv n) (v n).raw (trial B (v n))) ≤ totalLoss B u v n := by
  rw [score_square _ (v n).good (trial_fit s _),(v n).norm,
    show ∀ x y : ℝ,1-(1-x-y)=x+y by intros;ring,mul_add,trial_distance s,trial_cost s,
    ←mul_div_assoc,←add_div,totalLoss]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hd := dim_pos n
  have hs := mul_le_mul_of_nonneg_left (saturated s hp)
    (show 0 ≤ (↑(n+4:ℕ):ℝ)/dim n by positivity)
  rw [←mul_assoc,div_mul_cancel₀ _ hd.ne'] at hs
  have he : mid n*‖smaller B (v n)-expected B (v n)‖^2 ≤ rem B v n :=
    contraction_error s _
  linarith only [hs,he,distance_control s (v n)]

lemma loss_limit (hb : 0 < B) (u v : ∀ n,Wave n)
    (h : ∀ᶠ n in indices,TopPair (u n) (v n)) :
    Tendsto (totalLoss B u v) indices (𝓝 (33024*B)) := by
  have ht : Tendsto (fun n => (↑(n+4:ℕ):ℝ)/dim n) atTop (𝓝 1) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop dim_top).const_add 1
    rw [add_zero] at hh
    refine hh.congr fun n => ?_
    have hp := dim_pos n
    rw [show (↑(n+4:ℕ):ℝ)=dim n+1 by unfold dim;push_cast;ring]
    field_simp
  have h₀ := ((ht.mono_left within).mul (saturation_limit hb u v h)).add
    ((rem_limit hb v).mono_left within)
  have h₁ := (h₀.add (leakage_zero hb v)).div (((amp_limit hb).pow 2).mono_left within)
    (pow_pos (overlap_pos hb) 2).ne'
  rw [mul_zero,zero_add,add_zero,mul_div_cancel_left₀ _ (pow_pos (overlap_pos hb) 2).ne'] at h₁
  exact h₁

theorem trial_limit (hb : 0 < B) (u v : ∀ n,Wave n)
    (h : ∀ᶠ n in indices,TopPair (u n) (v n)) (he : 33024*B < ε) :
    ∀ᶠ n in indices,mid n*(1-score (mid n+shiftLv n) (v n).raw (trial B (v n))) ≤ ε := by
  filter_upwards [(large_positive hb).filter_mono within,h,
    (loss_limit hb u v h).eventually (gt_mem_nhds he)] with n s hp h'
  exact (trial_value s u v hp).trans h'.le

end
end XorOpenProblems.Transition
