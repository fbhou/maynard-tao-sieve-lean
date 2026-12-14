module

public import MaynardTaoAnalytic.MeanBound

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two affine localizations convert a first moment estimate
into a variance bound at the same squared error scale. -/
open Rates Topology Finset
variable {n : ℕ} {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q : ℝ}

def center (S : Finset (Fin n)) (p : ℝ) (f : L2Simplex n) := groupAxis S f - p • f
def move (S : Finset (Fin n)) (p v : ℝ) (f : L2Simplex n) := center S p f + v • f

lemma local_shift (he : A_u u f = q • f) (x : L2Simplex (n+1)) (t : ℝ) :
    localized u q (x + t • f) = localized u q x := by
  have h : ⟪f,A_u u x⟫ = q * ⟪f,x⟫ := by
    rw [← show ⟪A_u u f,x⟫ = ⟪f,A_u u x⟫ from A_u_isSymmetric u _ _,he,real_inner_smul_left]
  simp only [localized,← real_inner_self_eq_norm_sq,map_add,map_smul,he,inner_add_left,inner_add_right,
    real_inner_smul_left,inner_smul_right,h]
  ring

lemma moved_loss (he : A_u u f = q • f) (S : Finset (Fin (n+1))) (p t : ℝ) :
    localized u (M_var u) (move S p t f) =
      (M_var u-q)*‖move S p t f‖^2 + localized u q (groupAxis S f) := by
  have hh : localized u q (move S p t f) = localized u q (groupAxis S f) := by
    rw [move,center,local_shift he,sub_eq_add_neg,← neg_smul,local_shift he]
  unfold localized at *;linarith

lemma move_norm (S : Finset (Fin (n+1))) (p t : ℝ) (hf : ‖f‖ = 1)
    (ht : |t| = ‖center S p f‖) :
    ‖move S p t f‖^2 ≤ 4*‖center S p f‖^2 := by
  have h := norm_add_le (center S p f) (t • f)
  rw [norm_smul,Real.norm_eq_abs,ht,hf] at h
  unfold move
  nlinarith [norm_nonneg (center S p f+t • f),norm_nonneg (center S p f)]

lemma bias_difference (S : Finset (Fin (n+1))) (p t : ℝ) (f : L2Simplex (n+1)) :
    bias S p (move S p t f)-bias S p (move S p (-t) f) = 4*t*‖center S p f‖^2 := by
  let x := center S p f
  have hx : ⟪groupAxis S f,x⟫ - p*⟪f,x⟫ = ‖x‖^2 := by
    rw [← real_inner_smul_left,← inner_sub_left]
    exact real_inner_self_eq_norm_sq _
  change bias S p (x+t • f)-bias S p (x+(-t) • f) = 4*t*‖x‖^2
  simp only [bias,norm_add_sq_real,map_add,map_smul,inner_add_left,inner_add_right,
    real_inner_smul_left,inner_smul_right,norm_smul,norm_neg,groupAxis_symm S x f,
    real_inner_comm x (groupAxis S f)]
  rw [real_inner_comm x (groupAxis S f),real_inner_comm x f] at hx
  linarith [congrArg (t * ·) hx]


def varianceFactor (A D C : ℝ) := 1+4*A*(1+D)+A*C

lemma bias_arithmetic {A D C r v a b : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (he : a-b = 4*v*v^2)
    (h₁ : a^2 ≤ A*((1+D)*r*(4*v^2)+C*r^2)*(4*v^2))
    (h₂ : b^2 ≤ A*((1+D)*r*(4*v^2)+C*r^2)*(4*v^2)) :
    v^2 ≤ varianceFactor A D C * r := by
  by_contra! h
  have hx : r < v^2 := by
    unfold varianceFactor at h
    linarith [show 0 ≤ 4*A*(1+D)*r by positivity,show 0 ≤ A*C*r by positivity]
  have hx' := hr.trans_lt hx
  have h₃ : (v^2)^2 ≤ 4*A*(1+D)*r*v^2 + A*C*r^2 := by
    apply le_of_mul_le_mul_left _ hx'
    have hh := congrArg (fun x : ℝ => x^2) he
    linarith [sq_nonneg (a+b)]
  unfold varianceFactor at h
  linarith [mul_le_mul_of_nonneg_left hx.le (show 0 ≤ A*C*r by positivity),
    mul_lt_mul_of_pos_right h hx',mul_nonneg hr hx'.le]

theorem variance_of_cost {p A D C r : ℝ}
    (hf : ‖f‖ = 1) (he : A_u u f = q • f) (S : Finset (Fin (n+1)))
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hgap : M_var u - q ≤ D*r)
    (hloc : localized u q (groupAxis S f) ≤ C*r^2)
    (hm : ∀ g : L2Simplex (n+1), (bias S p g)^2 ≤
      A * (r*‖g‖^2 + localized u (M_var u) g) * ‖g‖^2) :
    ‖center S p f‖^2 ≤ varianceFactor A D C * r := by
  let v := ‖center S p f‖
  have hb (t : ℝ) (ht : |t| = v) :
      (bias S p (move S p t f))^2 ≤ A*((1+D)*r*(4*v^2)+C*r^2)*(4*v^2) := by
    let g := move S p t f
    have hn : ‖g‖^2 ≤ 4*v^2 := move_norm _ _ _ hf ht
    have hl : r*‖g‖^2 + localized u (M_var u) g ≤ (1+D)*r*(4*v^2)+C*r^2 := by
      rw [show localized u (M_var u) g = _ from moved_loss he S p t]
      change r*‖g‖^2 + ((M_var u-q)*‖g‖^2 + _) ≤ _
      linarith [mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖g‖),
        mul_le_mul_of_nonneg_left hn (show 0 ≤ (1+D)*r by positivity)]
    exact (hm g).trans (mul_le_mul (mul_le_mul_of_nonneg_left hl ha) hn (sq_nonneg _) (by positivity))
  have hv : |v| = v := abs_of_nonneg (norm_nonneg _)
  exact bias_arithmetic ha hd hc hr (bias_difference S p v f) (hb _ hv)
    (hb _ ((abs_neg v).trans hv))

end
end MaynardTaoAnalytic.Moments

