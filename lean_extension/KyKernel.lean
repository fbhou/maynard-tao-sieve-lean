module

public import KyJacBound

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

/-! The same uniform error works for the Gram kernel and each of
the three kernels in the defect form. -/
variable {n : ℕ} {B u v c : ℝ}

def K (B : ℝ) (n : ℕ) (u v : ℝ) :=
  jac u v * remain u v ^ (n+2) * win B n (ins u v) * win B n (ins v u)

def flat (B : ℝ) (n : ℕ) (u v : ℝ) := phi B (freq n*u)*phi B (freq n*v)
def cost (B : ℝ) := 2*B*(43+8*B)

lemma cost_positive (hb : 0 < B) : 0 < cost B := by
  unfold cost;positivity

lemma flat_range (B : ℝ) (n : ℕ) (x y : ℝ) : flat B n x y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (phi_nn _ _) (phi_nn _ _),(mul_le_of_le_one_left (phi_nn _ _) (phi_one _ _)).trans (phi_one _ _)⟩

lemma unit_product {x y a b : ℝ} (hy : y ∈ Icc 0 1) (ha : a ∈ Icc 0 1) :
    |x*y-a*b| ≤ |x-a|+|y-b| := by
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hy.2
  rw [abs_mul,abs_of_nonneg ha.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ha.2

lemma flat_one (s : Large B n) (hu : u ∈ Icc 0 (width B n)) (hv : v ∈ Icc 0 (width B n)) :
    |phi B (freq n*ins u v)-phi B (freq n*u)| ≤ 4*B*width B n := by
  have hb := freq_pos n
  refine (phi_lip B (mul_nonneg hb.le (ins_mem s.short hu hv).1)
    (mul_nonneg hb.le hu.1)).trans ?_
  rw [←mul_sub,abs_mul,abs_of_pos hb]
  linarith only [mul_le_mul_of_nonneg_left (ins_close s.short hu hv) hb.le,
    congrArg (· * width B n) (width_mul n B)]

lemma flat_diff (s : Large B n) (hu : u ∈ Icc 0 (width B n)) (hv : v ∈ Icc 0 (width B n)) :
    |flat B n (ins u v) (ins v u)-flat B n u v| ≤ 8*B*width B n := by
  have ht (z : ℝ) : phi B z ∈ Icc (0:ℝ) 1 := ⟨phi_nn _ _,phi_one _ _⟩
  unfold flat
  refine (unit_product (ht _) (ht _)).trans ?_
  linarith only [flat_one s hu hv,flat_one s hv hu]

lemma prefactor (s : Large B n) (hu : u ∈ Icc 0 (width B n)) (hv : v ∈ Icc 0 (width B n))
    (hc : c ∈ Icc (1-2*width B n) 1) :
    |c*jac u v*remain u v^(n+2)-(1-u)^(n+2)*(1-v)^(n+2)| ≤ 43*width B n := by
  have hp := (jac_bounds s.short hu hv).2.2
  have hc' : c ∈ Icc (0:ℝ) 1 := ⟨by linarith only [s.short,hc.1],hc.2⟩
  have hh : |c*jac u v-1| ≤ 42*width B n := by
    have he := unit_product (x:=jac u v) (b:=1) hc' (show (1:ℝ) ∈ Icc 0 1 from
      ⟨zero_le_one,le_rfl⟩)
    rw [one_mul,abs_of_nonpos (sub_nonpos.mpr hc.2),mul_comm (jac u v)] at he
    linarith only [hp,he,hc.1]
  have hr := remain_pos s.short hu hv
  have hv' : remain u v ^ (n+2) ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hr.le _,pow_le_one₀ hr.le (radius_bounds s.short hu hv).2⟩
  have ht := unit_product (x:=c*jac u v) (b:=(1-u)^(n+2)*(1-v)^(n+2)) hv'
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [one_mul] at ht
  linarith only [hh,ht,power_close s hu hv]

lemma kernel_diff (s : Large B n) (hu : u ∈ Icc 0 (width B n)) (hv : v ∈ Icc 0 (width B n))
    (hc : c ∈ Icc (1-2*width B n) 1) :
    |c*K B n u v-product B n u v| ≤ cost B := by
  let p := (1-u)^(n+2)*(1-v)^(n+2)
  let k := c*jac u v*remain u v^(n+2)
  have hu' := power_range s hu (by omega : n+2≤n+3)
  have hv' := power_range s hv (by omega : n+2≤n+3)
  have hp : p ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by linarith only [hu'.1]) (by linarith only [hv'.1]),
      (mul_le_of_le_one_left (by linarith only [hv'.1] : 0 ≤ (1-v)^(n+2)) hu'.2).trans hv'.2⟩
  have he : c*K B n u v-product B n u v =
      freq n*(k*flat B n (ins u v) (ins v u)-p*flat B n u v) := by
    rw [K,product,weight,weight,win_at _ _ hu.1,win_at _ _ hv.1,
      win_at _ _ (ins_mem s.short hu hv).1,win_at _ _ (ins_mem s.short hv hu).1]
    have hh := congrArg (· * (k*flat B n (ins u v) (ins v u)-p*flat B n u v))
      (sq_sqrt (freq_pos n).le)
    unfold k p flat at hh ⊢
    linarith only [hh]
  rw [he,abs_mul,abs_of_pos (freq_pos n)]
  have hh : |k*flat B n (ins u v) (ins v u)-p*flat B n u v| ≤
      (43+8*B)*width B n := by
    refine (unit_product (flat_range _ _ _ _) hp).trans ?_
    unfold k p
    linarith only [flat_diff s hu hv,prefactor s hu hv hc]
  refine (mul_le_mul_of_nonneg_left hh (freq_pos n).le).trans_eq ?_
  rw [mul_left_comm,width_mul,cost,mul_comm]

end
end XorOpenProblems.Ky
