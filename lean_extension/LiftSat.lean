module

public import LiftRate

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

/-! Only the sum on the smaller simplex and the top bound on the
larger one enter the saturation argument. No simplicity is needed
for the second eigenvalue. -/
variable {n : ℕ} {B ε : ℝ}

def massS (B : ℝ) (u : Wave n) := ⟪smaller B u,smaller B u⟫
def massL (B : ℝ) (u : Wave n) := ⟪larger B u,larger B u⟫
def restS (B : ℝ) (u v : Wave n) :=
  massS B u+massS B v-(gram (smaller B u) (smaller B v)).top
def errE (B : ℝ) (u v : Wave n) :=
  (1+2*allowance B n)/dim n +
    (massL B u+massL B v-past n*(massS B u+massS B v)) +
    sizeGap n*(2*massS B v-massL B v-restS B u v) +
    (sizeGap n-dim n*gap n)*restS B u v

lemma sum_forms (s : Large B n) (u : Wave n) :
    dim n*(formVal (mid n) (larger B u) (larger B u)+
      formVal (mid n) (smaller B u) (smaller B u)) ≤
      2*(dim n*u.lost)*massS B u+(1/2+allowance B n)/dim n := by
  have hd := dim_pos n
  have hh := corrected_self s u
  have h : dim n*u.lost ≤ 1 := by
    rw [mul_comm];exact (le_div_iff₀ hd).mp u.loss_bound.2
  have hp := mul_le_mul_of_nonneg_right h (rho_pos s.bpos).le
  have hn : 0 ≤ ⟪penalty B u,penalty B u⟫/dim n := by
    rw [real_inner_self_eq_norm_sq];positivity
  rw [corrected] at hh
  rw [massS]
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [mul_add (dim n) _ (_/dim n),mul_div_cancel₀ _ hd.ne']
  linarith only [hh,hp,mul_nonneg (sq_nonneg (dim n)) hn]

lemma saturated (s : Large B n) {u v : Wave n} (hp : TopPair u v) :
    dim n*formVal (mid n+shiftLv n) (larger B v) (larger B v) ≤ errE B u v := by
  have h₁ := sum_forms s u
  have h₂ := sum_forms s v
  rw [hp.high] at h₁
  rw [hp.next] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (prev_pair (smaller B u) (smaller B v)) (dim_pos n).le
  have h₄ := next_floor (larger B u)
  have h₅ : (1+2*allowance B n)/dim n=2*((1/2+allowance B n)/dim n) := by ring
  have he := congrArg (· * massL B v) (shiftLv_eq n)
  rw [errE,h₅]
  unfold restS
  simp only [massS,massL,sizeGap,past,formVal] at *
  linarith only [h₁,h₂,h₃,h₄,he]

lemma saturation_limit (hb : 0 < B) (u v : ∀ n,Wave n)
    (h : ∀ᶠ n in indices,TopPair (u n) (v n)) :
    Tendsto (fun n => errE B (u n) (v n)) indices (𝓝 0) := by
  have h₁ := small_norm hb u
  have h₂ := small_norm hb v
  have h₃ := small_limit hb u v (h.mono fun _ hn => hn.orth)
  rw [mul_zero] at h₃
  have h₄ := large_norm hb u
  have h₅ := large_norm hb v
  have hr : Tendsto (fun n => restS B (u n) (v n)) indices (𝓝 (overlap B^2)) := by
    have h₆ := (h₁.add h₂).sub ((h₁.max h₂).add h₃.abs)
    rw [max_self,abs_zero,add_zero,add_sub_cancel_right] at h₆
    exact h₆
  have he := (((allowance_zero B).const_mul 2).const_add 1).div_atTop dim_top
  have hx := (h₄.add h₅).sub ((past_limit.mono_left within).mul (h₁.add h₂))
  rw [one_mul,sub_self] at hx
  have hy := (((h₂.const_mul 2).sub h₅).sub hr)
  rw [two_mul,add_sub_cancel_right,sub_self] at hy
  have hz := ((he.mono_left within).add hx).add (sizeGap_mul hy)
  have hf := hz.add ((gap_near.mono_left within).mul hr)
  rw [zero_mul,zero_add,zero_add,zero_add] at hf
  exact hf

end
end XorOpenProblems.Transition
