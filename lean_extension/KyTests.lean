module

public import KyMismatch

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Assemble the two simplexes in one pair of tests. -/
variable {B : ℝ} {n : ℕ}

def tests (B : ℝ) (u v : Wave n) : Tests n where
  x := larger B u
  y := larger B v
  f := smaller B u
  k := smaller B v
  P := ⟨⟪penalty B u,penalty B u⟫/dim n,
    ⟪penalty B u,penalty B v⟫/dim n,⟪penalty B v,penalty B v⟫/dim n⟩

lemma penalty_nonneg (B : ℝ) (u v : Wave n) (x y : ℝ) :
    0 ≤ (tests B u v).P.act x y := by
  have ht : (tests B u v).P.act x y =
      (gram (penalty B u) (penalty B v)).act x y / dim n := by
    simp only [Block.act,tests,gram]
    ring
  rw [ht]
  exact div_nonneg (gram_nn _ _ _ _) (dim_pos n).le

structure TopPair (u v : Wave n) : Prop where
  high : u.lost = 0
  next : v.lost = gap (n+1)
  orth : ⟪u.vec,v.vec⟫ = 0

lemma estimates_of_pair (s : Large B n) {u v : Wave n} (h : TopPair u v) :
    (tests B u v).estimates (rho B) (allowance B n) := by
  refine ⟨penalty_nonneg B u v,?_,?_,?_⟩
  · have ht := corrected_self s u
    rw [h.high] at ht
    simp only [mul_zero,zero_mul,sub_zero,add_zero] at ht
    exact ht
  · have ht := corrected_self s v
    rw [h.next] at ht
    exact ht
  have ht := corrected_eq s u v
  rw [h.high,zero_add,h.next,h.orth,mul_zero,mul_zero,zero_add] at ht
  have hv := cross_scaled s u v
  rw [h.high,zero_add,h.next,←ht] at hv
  exact hv

lemma gram_error (s : Large B n) (u v : Wave n) :
    |dim n*(⟪larger B u,larger B v⟫-⟪smaller B u,smaller B v⟫)-
      diag B n*⟪u.vec,v.vec⟫| ≤ 2*cost B*(dim n*width B n) := by
  have h := mul_le_mul_of_nonneg_left (mass_kernel s (close_K s) u v) (dim_pos n).le
  rw [←abs_of_nonneg (dim_pos n).le,←abs_mul,abs_of_nonneg (dim_pos n).le] at h
  rw [larger_pair s,diagonal_pair s,crossing_mass s,mul_sub,mul_add,
    mul_div_cancel₀ _ (dim_pos n).ne',abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor <;> linarith only [hl,hr]

lemma difference_limit (hb : 1 ≤ B) (u v : ∀ n,Wave n) {c : ℝ}
    (h : ∀ᶠ n in indices,⟪(u n).vec,(v n).vec⟫ = c) :
    Tendsto (fun n => dim n*(⟪larger B (u n),larger B (v n)⟫-
      ⟪smaller B (u n),smaller B (v n)⟫)) indices (𝓝 (rho B*c)) := by
  have ht := ((width_tiny B).const_mul (2*cost B)).mono_left within
  rw [mul_zero] at ht
  have hz : Tendsto (fun n => dim n*(⟪larger B (u n),larger B (v n)⟫-
      ⟪smaller B (u n),smaller B (v n)⟫)-diag B n*c) indices (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [h,(large_eventually hb).filter_mono within] with n hh hn
    rw [Real.norm_eq_abs,←hh]
    exact gram_error hn (u n) (v n)
  have hm := hz.add (((diag_limit hb).mul_const c).mono_left within)
  rw [zero_add] at hm
  exact hm.congr fun n => sub_add_cancel _ _

lemma approx_of_pairs (hb : 1 ≤ B) (u v : ∀ n,Wave n)
    (h : ∀ᶠ n in indices,TopPair (u n) (v n)) :
    Approx (fun n => tests B (u n) (v n)) (overlap B^2) (rho B) := by
  have h₁ := h.mono fun _ hn => hn.orth
  have h₂ (w : ∀ n,Wave n) : ∀ᶠ n in indices,⟪(w n).vec,(w n).vec⟫ = 1 :=
    Eventually.of_forall fun n => by rw [real_inner_self_eq_norm_sq,(w n).unit,one_pow]
  have h₃ := small_pair_limit hb u v h₁
  have h₄ := difference_limit hb u u (h₂ u)
  have h₅ := difference_limit hb v v (h₂ v)
  have h₆ := difference_limit hb u v h₁
  rw [mul_zero] at h₃ h₆
  rw [mul_one] at h₄ h₅
  exact ⟨small_diag_limit hb u,small_diag_limit hb v,h₃,h₄,h₅,h₆⟩

end
end XorOpenProblems.Ky
