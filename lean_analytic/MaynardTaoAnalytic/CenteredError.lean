module

public import MaynardTaoAnalytic.RecoilError
public import MaynardTaoAnalytic.KernelCenter

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Center the error in both variables before taking any
weighted bounds. All estimates below include the endpoints. -/
open Set Relative

def variation (q : Binary) (s t : ℝ) :=
  kernel (Mk_val 3) q s t-kernel target small s t
def subtractEdge (q : Binary) (s t : ℝ) :=
  variation q s t-centerWeight t*variation q s 0

variable {q : Binary} {s t : ℝ}

lemma Profile.swap_var (hq : Profile q) (s t : ℝ) : variation q s t=variation q t s := by
  rw [variation,variation,kernel_symmetric hq.reg hq.sym,kernel_symmetric small_reg small_flip target s t]

lemma Profile.var_eq (hq : Profile q) (s t : ℝ) :
    variation q s t = jointError q s t-2*recoilError q s t := by
  rw [variation,kernel,kernel,joint_identity hq.reg,recoil_identity hq.reg];ring

lemma Profile.var_axis (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) :
    |variation q s 0| ≤ 25*(1-s)^2*tol := by
  rw [hq.var_eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hq.joint_zero hs,hq.recoil_zero hs]

lemma Profile.var_change (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |subtractEdge q s t| ≤ 467*(1-s)^2*t*tol := by
  have he : subtractEdge q s t = (jointError q s t-jointError q s 0 -
      2*(recoilError q s t-recoilError q s 0)) + (1-centerWeight t)*variation q s 0 := by
    unfold subtractEdge
    rw [hq.var_eq,hq.var_eq];ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul]
  linarith only [hq.joint_change hs ht.1,hq.recoil_change hs ht.1,
    mul_le_mul (center_lip ht) (hq.var_axis hs) (abs_nonneg _) (by linarith [ht.1])]

lemma Profile.var_off (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : 1 < s+t) :
    |centered (variation q) s t| ≤ 75*(1-s)^2*(1-t)^2*tol := by
  have hn : variation q s t=0 := by rw [variation,kernel_off _ _ h,kernel_off _ _ h,sub_self]
  have h₀ : |variation q 0 0| ≤ 25*tol := by
    simpa using hq.var_axis (s:=0) ⟨le_rfl,zero_le_one⟩
  have he : centered (variation q) s t =
      centerWeight s*centerWeight t*variation q 0 0 -
      (centerWeight s*variation q t 0 + centerWeight t*variation q s 0) := by
    rw [centered,hn];ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  simp only [abs_mul]
  have hh := mul_le_mul (center_bound hs) (center_bound ht) (abs_nonneg _) (sq_nonneg _)
  linarith only [mul_le_mul hh h₀ (abs_nonneg _) (by positivity),
    mul_le_mul (center_bound hs) (hq.var_axis ht) (abs_nonneg _) (sq_nonneg _),
    mul_le_mul (center_bound ht) (hq.var_axis hs) (abs_nonneg _) (sq_nonneg _)]

lemma Profile.var_small (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h : t ≤ s) :
    |centered (variation q) s t| ≤ 4000*(1-s)^2*(1-t)^2*t*tol := by
  have hh := tol_nn
  by_cases ht' : t ≤ 1/2
  · have he : centered (variation q) s t =
        subtractEdge q s t-centerWeight s*subtractEdge q 0 t := by
      rw [centered,subtractEdge,subtractEdge,hq.swap_var 0 t]
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h₀ := hq.var_change (s:=0) ⟨le_rfl,zero_le_one⟩ ht
    have hp : 1 ≤ 4*(1-t)^2 := by nlinarith [sq_nonneg (1-2*t)]
    have hs' := mul_nonneg (mul_nonneg (sq_nonneg (1-s)) ht.1) hh
    linarith only [hq.var_change hs ht,
      mul_le_mul (center_bound hs) h₀ (abs_nonneg _) (sq_nonneg _),
      mul_le_mul_of_nonneg_right hp hs',hs']
  refine (hq.var_off hs ht (by linarith)).trans ?_
  have h₀ : 75 ≤ 4000*t := by linarith
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg
    (mul_nonneg (sq_nonneg (1-s)) (sq_nonneg (1-t))) hh)]

end
end MaynardTaoAnalytic.Quartic

