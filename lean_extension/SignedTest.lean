module

public import SignedDilation

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The signed estimate allows a power chosen independently of the
dimension of the simplex. This removes the small-gap assumption and the
discarded-word error from the reciprocal bound. -/
variable {n : ℕ} {g m t : ℝ}

def tiltedRow (k : ℕ) (g m : ℝ) (f : CSimplex n) (t : ℝ) (x : Vec n) :=
  (Ioo (0:ℝ) 1).indicator (kernel k g m) t * inward (1-t) (extSimplex f) x

lemma tilted_fit (k : ℕ) (hg : 0 < g) (hm : 0 < m) (f : CSimplex n) :
    Fit 1 (stack (tiltedRow k g m f)) := by
  have hb : BFn ((Ioo (0:ℝ) 1).indicator (kernel k g m)) := by
    have hm₀ : Measurable (kernel k g m) := by unfold kernel; fun_prop
    refine ⟨hm₀.indicator measurableSet_Ioo,g⁻¹,
      (inv_pos.mpr hg).le,fun t => ?_⟩
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · have h0 := sub_pos.mpr ht.2
      have hl := mul_pos hm ht.1
      rw [indicator_of_mem ht,kernel,abs_of_pos (by positivity),inv_eq_one_div]
      have hw := pow_le_one₀ (n:=k) h0.le (sub_le_self (1:ℝ) ht.1.le)
      exact (div_le_div_of_nonneg_right hw (by positivity)).trans
        (one_div_le_one_div_of_le hg (le_add_of_nonneg_right hl.le))
    rw [indicator_of_notMem ht,abs_zero];positivity
  apply stack_fit
  · exact (hb.comp measurable_fst).mul ((ext_fit f).toBFn.comp
      (u:=fun x : ℝ × Vec n => (1-x.1)⁻¹ • x.2) (by fun_prop))
  intro t x h
  have ht : t ∈ Ioo (0:ℝ) 1 := Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul h)
  exact ⟨ht.1.le,(inward_fit (ext_fit f) (sub_pos.mpr ht.2)).supp _ (right_ne_zero_of_mul h)⟩

lemma tilted_score (k : ℕ) (u : Fin (n+2) → ℝ) {f : CSimplex (n+2)}
    (hf : ‖toL2 f‖ = 1) (he : A_u u (toL2 f) = (m-g) • toL2 f)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    m * mass (tiltedRow k g m f t) - qForm u (tiltedRow k g m f t) =
      kernel k g m t ^ 2 * (1-t)^(n+2) * (g+(m-g)*t) := by
  have hr := sub_pos.mpr ht.2
  have hb : tiltedRow k g m f t = fun x =>
      kernel k g m t * inward (1-t) (extSimplex f) x := by
    ext x;rw [tiltedRow,indicator_of_mem ht]
  rw [hb,mass_scale,qForm_scale,inward_mass _ hr,inward_form _ hr,
    raw_form (ext_fit f).trial,mass_lift (ext_fit f).trial,ext_lift,he,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hf]
  ring

lemma tilted_dot (k : ℕ) (g m : ℝ) (f : CSimplex (n+2)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Relative.dot (tiltedRow k g m f t) (extSimplex f) =
    kernel k g m t * ⟪shrink (sub_pos.mpr ht.2) (sub_le_self _ ht.1.le) f,toL2 f⟫ := by
  have hb : tiltedRow k g m f t = fun x =>
      kernel k g m t * inward (1-t) (extSimplex f) x := by
    ext x;rw [tiltedRow,indicator_of_mem ht]
  rw [hb,dot_scale]
  exact congrArg (_ * ·) (dot_lift
    ((inward_fit (ext_fit f) (sub_pos.mpr ht.2)).widen (sub_le_self _ ht.1.le)).trial f)

lemma universal_score {f : CSimplex (n+2)}
    (hf : Signed.Above (m-g) f) (hm : 0 < m) (hg : 0 < g)
    {k : ℕ} (hk : (k:ℝ) = 516*(↑(n+2:ℕ):ℝ)) (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel k g m t - (k:ℝ)/m*(1-t)^k ≤
    2*Relative.dot (tiltedRow k g m f t) (extSimplex f) -
      (m*mass (tiltedRow k g m f t) - qForm (units (n+2)) (tiltedRow k g m f t)) := by
  have hd := Signed.overlap hf (sub_pos.mpr ht.2) (sub_lt_self 1 ht.1)
  rw [tilted_dot k g m f ht,tilted_score k _ hf.unit hf.eigen ht]
  have hp := kernel_nonneg k hg hm ht
  have hx := mul_le_mul_of_nonneg_left hd hp
  have hc := mul_le_mul_of_nonneg_left (kernel_small k hg hm ht)
      (mul_nonneg hp (pow_nonneg (sub_pos.mpr ht.2).le (n+2)))
  have hy : kernel k g m t * (516*(↑(n+2:ℕ):ℝ)*t) ≤ (k:ℝ)/m*(1-t)^k := by
    have hl := mul_pos hm ht.1
    rw [←hk,kernel,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (add_pos hg hl) hm]
    linarith only [show 0 ≤ (1-t)^k*k*g by have := sub_pos.mpr ht.2; positivity]
  linarith only [hx,hc,hy]

lemma universal_integral {f : CSimplex (n+2)}
    (hf : Signed.Above (m-g) f) (hm : 0 < m) (hg : 0 < g)
    {k : ℕ} (hk : (k:ℝ) = 516*(↑(n+2:ℕ):ℝ)) :
    let F := stack (tiltedRow k g m f)
    (Real.log (1+m/g)-harmonicSum k)/m - 1/m ≤
      2*Relative.dot (marginal F) (extSimplex f) -
      (m*mass F-qForm (Fin.snoc (units (n+2)) 0) F) := by
  intro F
  have hF : Fit 1 F := tilted_fit k hg hm f
  have he := integrated_error k hm
  rw [integral_const_mul] at he
  have hd : (∫ t in Ioo (0:ℝ) 1,(k:ℝ)/m*(1-t)^k) ≤ 1/m := by
    rw [show 72/m=72*(1/m) by ring] at he
    linarith only [he]
  refine le_trans (sub_le_sub (dilation_integral_ge hg hm) hd) ?_
  have hi := (kernel_cont k hg hm).integrableOn_Icc (μ:=volume) |>.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun t : ℝ => (k:ℝ)/m*(1-t)^k) (Ioo 0 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => (k:ℝ)/m*(1-t)^k) (Icc 0 1)
    ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp := (hF.q_int (units (n+2))).integrableOn (s:=Ioo (0:ℝ) 1)
  have hq := (hF.mass_int.integrableOn (s:=Ioo (0:ℝ) 1)).integrable.const_mul m
  have hr := (((hF.dot_int (ext_fit f)).intervalInt 0 1).mono_set
    Ioo_subset_Icc_self).integrable.const_mul 2
  unfold kernel at hi
  rw [hF.q_rows,hF.mass_rows,hF.dot_marg (ext_fit f),zero_mul,add_zero,
    integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo,
    ←integral_const_mul,←integral_const_mul,←integral_sub hq hp,
    ←integral_sub hr (hq.sub' hp),←integral_sub hi hj]
  refine setIntegral_mono_on (hi.integrable.sub' hj)
    (hr.sub' (hq.sub' hp)) measurableSet_Ioo ?_
  intro t ht
  unfold F
  rw [row_stack]
  exact universal_score hf hm hg hk ht

end
end XorOpenProblems.Bridge
