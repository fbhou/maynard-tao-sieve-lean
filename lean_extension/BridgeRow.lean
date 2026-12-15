module

public import BridgeShrink
public import MaynardTaoAnalytic.AsymptoticsAndIncrementLower

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A family of bounded tests on the marked simplex.  The factor
(1-t)^n keeps the long end of the integral harmless. -/
variable {n : ℕ} {g m t : ℝ}

def kernel (n : ℕ) (g m t : ℝ) := (1-t)^n / (g+m*t)

def trialRow (g m : ℝ) (f : CSimplex n) (t : ℝ) (x : Vec n) :=
  (Ioo (0:ℝ) 1).indicator (kernel n g m) t * inward (1-t) (extSimplex f) x

lemma kernel_cont (n : ℕ) (hg : 0 < g) (hm : 0 < m) :
    ContinuousOn (kernel n g m) (Icc (0:ℝ) 1) :=
  (continuousOn_const.sub continuousOn_id |>.pow n).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (by
      intro t ht
      exact (add_pos_of_pos_of_nonneg hg (mul_nonneg hm.le ht.1)).ne')

lemma profile_fit (hg : 0 < g) (hm : 0 < m) (f : CSimplex n) :
    Fit 1 (stack (trialRow g m f)) := by
  have hb : BFn ((Ioo (0:ℝ) 1).indicator (kernel n g m)) := by
    have hm₀ : Measurable (kernel n g m) := by unfold kernel; fun_prop
    refine ⟨hm₀.indicator measurableSet_Ioo,g⁻¹,
      (inv_pos.mpr hg).le,fun t => ?_⟩
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · have h0 := sub_pos.mpr ht.2
      have hl := mul_pos hm ht.1
      rw [indicator_of_mem ht,kernel,abs_of_pos (by positivity),inv_eq_one_div]
      have hw := pow_le_one₀ (n:=n) h0.le (sub_le_self (1:ℝ) ht.1.le)
      exact (div_le_div_of_nonneg_right hw (by positivity)).trans
        (one_div_le_one_div_of_le hg (le_add_of_nonneg_right hl.le))
    rw [indicator_of_notMem ht,abs_zero];positivity
  apply stack_fit
  · exact (hb.comp measurable_fst).mul ((ext_fit f).toBFn.comp
      (u:=fun x : ℝ × Vec n => (1-x.1)⁻¹ • x.2) (by fun_prop))
  intro t x h
  have ht : t ∈ Ioo (0:ℝ) 1 := Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul h)
  exact ⟨ht.1.le,(inward_fit (ext_fit f) (sub_pos.mpr ht.2)).supp _ (right_ne_zero_of_mul h)⟩

lemma row_score (u : Fin (n+2) → ℝ) {f : CSimplex (n+2)}
    (hf : ‖toL2 f‖ = 1) (he : A_u u (toL2 f) = (m-g) • toL2 f)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    m * mass (trialRow g m f t) - qForm u (trialRow g m f t) =
      kernel (n+2) g m t ^ 2 * (1-t)^(n+2) * (g+(m-g)*t) := by
  have hr := sub_pos.mpr ht.2
  have hb : trialRow g m f t = fun x =>
      kernel (n+2) g m t * inward (1-t) (extSimplex f) x := by
    ext x;rw [trialRow,indicator_of_mem ht]
  rw [hb,mass_scale,qForm_scale,inward_mass _ hr,inward_form _ hr,
    raw_form (ext_fit f).trial,mass_lift (ext_fit f).trial,ext_lift,he,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hf]
  ring

lemma row_dot (g m : ℝ) (f : CSimplex (n+2)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Relative.dot (trialRow g m f t) (extSimplex f) =
    kernel (n+2) g m t * ⟪shrink (sub_pos.mpr ht.2) (sub_le_self _ ht.1.le) f,toL2 f⟫ := by
  have hb : trialRow g m f t = fun x =>
      kernel (n+2) g m t * inward (1-t) (extSimplex f) x := by
    ext x;rw [trialRow,indicator_of_mem ht]
  rw [hb,dot_scale]
  exact congrArg (_ * ·) (dot_lift
    ((inward_fit (ext_fit f) (sub_pos.mpr ht.2)).widen (sub_le_self _ ht.1.le)).trial f)

end
end XorOpenProblems.Bridge
