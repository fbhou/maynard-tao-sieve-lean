module

public import KyMixed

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

/-! The off-diagonal discrepancy is of order 1/(d² M_d). -/
variable {B : ℝ} {n : ℕ}

def allowance (B : ℝ) (n : ℕ) :=
  cost B * (4*B+6) * (dim n * width B n)

lemma allowance_zero (B : ℝ) : Tendsto (allowance B) atTop (𝓝 0) := by
  have h := (width_tiny B).const_mul (cost B*(4*B+6))
  rw [mul_zero] at h
  exact h

lemma cross_scaled (s : Large B n) (u v : Wave n) :
    |dim n^2*(formVal (mid n) (atPos B u (last n)) (atPos B v (penult n))+
      formVal (mid n) (smaller B u) (smaller B v)-
      (u.lost+v.lost)*⟪smaller B u,smaller B v⟫)| ≤ allowance B n := by
  let p := cost B*width B n
  have hd := dim_pos n
  have hp : 0 ≤ p := mul_nonneg (cost_positive s.base).le s.pos.le
  have scale (w : Wave n) {x : ℝ} (h : |x| ≤ p*2) :
      |dim n^2*w.lost*x| ≤ dim n*(p*2) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) w.loss_bound.1)]
    have hl := (le_div_iff₀ hd).mp w.loss_bound.2
    exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hl hd.le]) h (abs_nonneg _) hd.le
  have hl := scale u (mass_kernel s (close_left s) u v)
  have hr := scale v (mass_kernel s (close_right s) u v)
  have h := form_kernel s (close_rest s) u v
  have hk := mul_le_mul_of_nonneg_left h (sq_nonneg (dim n))
  rw [←abs_of_nonneg (sq_nonneg (dim n))] at hk
  rw [←abs_mul,abs_of_nonneg (sq_nonneg (dim n))] at hk
  have he : dim n^2*(cost B*width B n*((4*B+2)/dim n)) = dim n*p*(4*B+2) := by
    unfold p;field_simp
  rw [he] at hk
  rw [crossing_form s]
  have ha : allowance B n = dim n*p*(4*B+6) := by unfold allowance p;ring
  rw [ha,abs_le]
  obtain ⟨l₁,l₂⟩ := abs_le.mp hl
  obtain ⟨r₁,r₂⟩ := abs_le.mp hr
  obtain ⟨k₁,k₂⟩ := abs_le.mp hk
  constructor <;> linarith only [l₁,l₂,r₁,r₂,k₁,k₂]

def corrected (B : ℝ) (u v : Wave n) :=
  formVal (mid n) (larger B u) (larger B v)+
  formVal (mid n) (smaller B u) (smaller B v)+
  ⟪penalty B u,penalty B v⟫/dim n

lemma corrected_eq (s : Large B n) (u v : Wave n) :
    dim n^2*(corrected B u v-(u.lost+v.lost)*⟪smaller B u,smaller B v⟫) =
      dim n*((u.lost*diag B n+u.lam*extra B n)*⟪u.vec,v.vec⟫)+
      dim n^2*(formVal (mid n) (atPos B u (last n)) (atPos B v (penult n))+
        formVal (mid n) (smaller B u) (smaller B v)-
        (u.lost+v.lost)*⟪smaller B u,smaller B v⟫) := by
  have hd := dim_pos n
  rw [corrected,larger_energy s,←diagonal_form s]
  field_simp
  ring

lemma corrected_self (s : Large B n) (u : Wave n) :
    dim n^2*(corrected B u u-2*u.lost*⟪smaller B u,smaller B u⟫) ≤
      1/2-rho B+dim n*u.lost*rho B+allowance B n := by
  rw [two_mul u.lost,corrected_eq s,real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one]
  have hl := mul_le_mul_of_nonneg_left (diag_bounds s).2 (mul_nonneg (dim_pos n).le u.loss_bound.1)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u.upper (extra_nn s)) (dim_pos n).le
  have ht := extra_bound s
  rw [freq] at ht
  linarith only [hl,hu,ht,(abs_le.mp (cross_scaled s u u)).2]

end
end XorOpenProblems.Ky
