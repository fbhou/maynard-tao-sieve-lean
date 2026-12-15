module

public import SignedAxis

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A uniform estimate on the integral of the signed square over the
whole space when just one coordinate is changed. -/
variable {n : ℕ} {lam r : ℝ} {f : CSimplex (n+2)}

lemma Above.mass (hf : Above lam f) : Empirical.mass (extSimplex f) = 1 := by
  rw [Marked.mass_lift (ext_fit f).trial,ext_lift,hf.unit,one_pow]

lemma Above.cap (hf : Above lam f) : lam ≤ 2*Mk_val (n+1) := by
  have h := inner_A_u_le_M_var (units (n+2)) (toL2 f)
  rw [hf.eigen,real_inner_smul_right,real_inner_self_eq_norm_sq,hf.unit,one_pow,mul_one,mul_one] at h
  have h₀ : 1 ≤ Mk_val (n+1) :=
    (show Mk_val 1 = 1 from M1_eq_one).symm.le.trans
      (Mk_val_mono (by omega))
  have hd : 1/(↑(n+2:ℕ):ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  change lam ≤ Mk_val (n+2) at h
  have hk : Mk_val (n+2)-Mk_val (n+1)<1 := (Mk_increment_lt_inv n).2.trans_le hd
  linarith only [h,h₀,hk]

lemma Above.sym (hf : Above lam f) : Low.Symmetric (extSimplex f) :=
  Low.sym_C (eigenspace_above_Mk_prev_symmetric hf.strict hf.eigen)

lemma Above.insert (hf : Above lam f) (i : Fin (n+2)) (t : ℝ) (x : Vec (n+1)) :
    extSimplex f (i.insertNth t x) = layer f t x := by
  rw [on_layer]
  exact (hf.sym.sym.insert i t x).trans (hf.sym.sym.insert (Fin.last _) t x).symm

lemma partial_change (hf : Above lam f) (hr : 1/2 ≤ r) (hr' : r < 1) :
    (∫ t in Icc (0:ℝ) 1,changes f r t) ≤ 128*(1-r) := by
  have hp := radial_integral hf (by linarith : 0 < r) hr'
  have hn : 0 ≤ ∫ t in Icc (0:ℝ) 1,changes f r t :=
    integral_nonneg (changes_nonneg _ _)
  have hm : 0 < Mk_val (n+1) := (Mk_val_nonneg n).trans_lt
    (Mk_val_strict_mono (Nat.lt_succ_self _))
  apply le_of_mul_le_mul_left _ hm
  linarith only [hp,mul_le_mul_of_nonneg_right hf.cap (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 1/4 ≤ r^2 by nlinarith) hm.le) hn]

lemma one_position (hf : Above lam f) (i : Fin (n+2)) (hr : 1/2 ≤ r) (hr' : r < 1) :
    jump (extSimplex f ∘ axis i r) (extSimplex f) ≤ 258*(1-r) := by
  have hr₀ : 0 < r := by linarith
  let F := extSimplex f
  have h := jump_cut i (ext_fit f) (axis_fit i hr₀ hr'.le (ext_fit f))
  have hh (t : ℝ) : slice i (F ∘ axis i r) t = layer f (r*t) := by
    ext x
    rw [slice,Function.comp_apply,axis_at]
    exact hf.insert i _ _
  have he (t : ℝ) : slice i F t = layer f t := funext (hf.insert i t)
  change jump (F ∘ axis i r) F + mass F ≤ mass (F ∘ axis i r) +
    2*∫ t in Icc (0:ℝ) 1,jump (slice i (F ∘ axis i r) t) (slice i F t) at h
  simp_rw [hh,he] at h
  have hv : mass (F ∘ axis i r) ≤ 1+2*(1-r) := by
    apply le_of_mul_le_mul_left _ hr₀
    rw [axis_mass i hr₀ hr'.le (ext_fit f),hf.mass]
    nlinarith
  have h₁ := partial_change hf hr hr'
  unfold changes at h₁
  unfold F at h hv
  rw [hf.mass] at h
  linarith only [h,hv,h₁]

end
end XorOpenProblems.Signed
