module

public import KyChange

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

/-! Uniform bounds on the square. It is essential to keep the
additional q in the discrepancy of the radius factors. -/
variable {q u v x y : ℝ}

lemma power_abs (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (j : ℕ) :
    |x^j-y^j| ≤ j*|x-y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : x^(j+1)-y^(j+1) = x*(x^j-y^j)+(x-y)*y^j := by
      rw [pow_succ,pow_succ];ring
    rw [h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ih
    rw [abs_mul,abs_of_nonneg (pow_nonneg hy.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)

lemma jac_bounds (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    0 ≤ jac u v ∧ jac u v ≤ 8 ∧ |jac u v-1| ≤ 40*q := by
  have h := unit_denom hq hu hv
  have hp := denom_pos hq hu hv
  have h₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h.1 3
  have h₁ := pow_le_one₀ hp.le h.2 (n:=3)
  have h₂ := one_add_mul_le_pow (show -2 ≤ -(u*v) by linarith only [h.1]) 3
  rw [←sub_eq_add_neg] at h₂
  push_cast at h₂

  have h₃ := mul_nonneg hu.1 hv.1
  have h₄ := mul_le_of_le_one_left hv.1 (show u ≤ 1 by linarith only [hu.2,hq])
  have h₅ := mul_le_mul_of_nonneg_left h₀ (hu.1.trans hu.2)
  have h₆ : 0 ≤ (1-u)*(1-v) := mul_nonneg (by linarith only [hu.2,hq])
    (by linarith only [hv.2,hq])
  rw [jac,abs_le]
  have hd := pow_pos hp 3
  refine ⟨div_nonneg h₆ hd.le,(div_le_iff₀ hd).mpr ?_,?_,?_⟩
  · linarith only [h₀,h₄,hu.1]
  · rw [le_sub_iff_add_le,le_div_iff₀ hd]
    linarith only [h₅,h₁,h₃,hu.2,hv.2,hu.1]
  · rw [sub_le_iff_le_add,div_le_iff₀ hd]
    linarith only [h₅,h₂,h₄,hv.2,hu.1,hv.1]

lemma radius_bounds (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    remain u v ∈ Icc (1-2*q) 1 := by
  have ha := ins_mem hq hu hv
  have hb := ins_mem hq hv hu
  rw [remain]
  exact ⟨by linarith only [ha.2,hb.2],by linarith only [ha.1,hb.1]⟩

lemma power_close {B : ℝ} {n : ℕ} (s : Large B n)
    (hu : u ∈ Icc 0 (width B n)) (hv : v ∈ Icc 0 (width B n)) :
    |(remain u v)^(n+2)-(1-u)^(n+2)*(1-v)^(n+2)| ≤ width B n := by
  have h₁ : remain u v ∈ Icc 0 1 :=
    ⟨(remain_pos s.short hu hv).le,(radius_bounds s.short hu hv).2⟩
  have hx : 0 ≤ 1-u := by linarith only [hu.2,s.short]
  have hy : 0 ≤ 1-v := by linarith only [hv.2,s.short]
  have h₂ : (1-u)*(1-v) ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hx hy,
    (mul_le_of_le_one_left hy (sub_le_self _ hu.1)).trans (sub_le_self _ hv.1)⟩
  rw [←mul_pow]
  refine (power_abs h₁ h₂ (n+2)).trans ?_
  have he := mul_le_mul (show (↑(n+2:ℕ):ℝ) ≤ dim n from Nat.cast_le.mpr (by omega))
    (remain_close s.short hu hv) (abs_nonneg _) (dim_pos n).le
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right s.bound s.pos.le,s.pos]

end
end XorOpenProblems.Ky
