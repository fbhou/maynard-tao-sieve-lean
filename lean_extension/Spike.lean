module

public import Adjacent

@[expose] public section

namespace XorOpenProblems.Charge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Gap
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Continuous triangular densities converging to evaluation at the zero face. -/

def width (k : ℕ) : ℝ := 1/((k:ℝ)+1)
lemma width_pos (k : ℕ) : 0 < width k := by unfold width; positivity
lemma width_lim : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
def pulse (k : ℕ) (t : ℝ) := 2/width k * max (1-t/width k) 0
lemma pulse_cont (k : ℕ) : Continuous (pulse k) := by unfold pulse; fun_prop
lemma pulse_nonneg (k : ℕ) (t : ℝ) : 0 ≤ pulse k t :=
  mul_nonneg (div_nonneg (by norm_num) (width_pos k).le) (le_max_right _ _)
lemma pulse_zero {k : ℕ} {t : ℝ} (h : width k ≤ t) : pulse k t = 0 := by
  have hv : 1 ≤ t/width k := (one_le_div (width_pos k)).mpr h
  rw [pulse,max_eq_right (sub_nonpos.mpr hv),mul_zero]
lemma pulse_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : pulse k t ≤ 2/width k := by
  have h := width_pos k
  exact mul_le_of_le_one_right (div_nonneg (by norm_num) h.le)
    (max_le (sub_le_self _ (div_nonneg ht h.le)) zero_le_one)
lemma pulse_mul (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : t*pulse k t ≤ 2 := by
  rcases le_total (width k) t with h|h
  · rw [pulse_zero h,mul_zero];norm_num
  have hp := width_pos k
  calc
    _ ≤ width k*(2/width k) := mul_le_mul h (pulse_le k ht) (pulse_nonneg k t) hp.le
    _ = 2 := by field_simp
lemma pulse_integral (k : ℕ) : (∫ t in (0:ℝ)..width k,pulse k t) = 1 := by
  have h := width_pos k
  let F := fun t : ℝ => 2/width k*(t-t^2/(2*width k))
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) (width k)) : HasDerivAt F (pulse k x) x := by
    rw [uIcc_of_le h.le] at hx
    have hv : x/width k ≤ 1 := (div_le_one h).mpr hx.2
    rw [pulse,max_eq_left (sub_nonneg.mpr hv)]
    have i := hasDerivAt_id' x
    unfold F
    convert (i.sub ((i.pow 2).div_const (2*width k))).const_mul (2/width k) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((pulse_cont k).intervalIntegrable _ _)]
  unfold F
  field_simp
  ring

lemma pulse_limit (g : ℝ → ℝ) {b : ℝ} (hb : 0 < b) (hg : ContinuousOn g (Icc 0 b)) :
    Tendsto (fun k => ∫ t in (0:ℝ)..width k, pulse k t*g t) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) b := ⟨le_rfl,hb.le⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.continuousWithinAt_iff.mp (hg 0 h0) (ε/3) (by positivity)
  filter_upwards [width_lim.eventually (gt_mem_nhds (lt_min hb hδ))] with k hk
  have hw := width_pos k
  have hm : Icc (0:ℝ) (width k) ⊆ Icc 0 b := Icc_subset_Icc le_rfl (le_trans hk.le (min_le_left _ _))
  have hh := ContinuousOn.intervalIntegrable_of_Icc hw.le
    ((pulse_cont k).continuousOn.mul (hg.mono hm)) (μ:=volume)
  have hn : ‖∫ t in (0:ℝ)..width k, pulse k t*g t - pulse k t*g 0‖ ≤
      (2/width k*(ε/3))*|width k-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hw.le] at ht
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (pulse_nonneg k t),← dist_eq_norm]
    have ht0 : dist t 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_lt (lt_of_lt_of_le hk (min_le_right _ _))
    exact mul_le_mul (pulse_le k ht.1.le) (hu (hm ⟨ht.1.le,ht.2⟩) ht0).le
      dist_nonneg (by positivity)
  change IntervalIntegrable (fun t => pulse k t*g t) volume 0 (width k) at hh
  rw [intervalIntegral.integral_sub hh (((pulse_cont k).intervalIntegrable _ _).mul_const _),
    intervalIntegral.integral_mul_const,pulse_integral,one_mul,sub_zero,abs_of_pos hw] at hn
  rw [dist_eq_norm]
  apply hn.trans_lt
  field_simp
  linarith

variable {n : ℕ}

def spike (n k : ℕ) : CSimplex (n+1) := BoundedContinuousFunction.mkOfCompact
  ⟨fun x => pulse k (x.1 (Fin.last n)), (pulse_cont k).comp
     ((continuous_apply _).comp continuous_subtype_val)⟩

lemma spike_value (k : ℕ) (x : simplex (n+1)) :
    spike n k x = pulse k (x.1 (Fin.last n)) := rfl

lemma ext_mult {d : ℕ} (f g : CSimplex d) (x : Vec d) :
    extSimplex (f*g) x = extSimplex f x * extSimplex g x := by
  by_cases hx : x ∈ simplex d
  · simp only [extSimplex_of_mem _ hx];rfl
  simp [extSimplex_of_notMem _ hx]

lemma ext_bound {d : ℕ} (f : CSimplex d) (x : Vec d) :
    ‖extSimplex f x‖ ≤ ‖f‖ := by
  by_cases hx : x ∈ simplex d
  · rw [extSimplex_of_mem _ hx]
    exact f.norm_coe_le_norm _
  simp [extSimplex_of_notMem _ hx]

lemma integrated_total (h : CSimplex (n+1)) :
    (∫ x, extSimplex h x) = ∫ y, extSimplex (integrated h) y := by
  rw [slice_integral (Fin.last n) (extSimplex_integrable_vol h),
      integral_integral_swap (slice_integrable (Fin.last n) (extSimplex_integrable_vol h))]
  rw [ext_integrated]
  simp only [T_op,onSimplex_extSimplex]

lemma spike_row (h : CSimplex (n+1)) (k : ℕ) (y : Vec n) :
    extSimplex (integrated (spike n k*h)) y =
        ∫ t in (0:ℝ)..width k,pulse k t*extSimplex h ((Fin.last n).insertNth t y) := by
  rw [ext_integrated,T_op,onSimplex_extSimplex,intervalIntegral.integral_of_le (width_pos k).le,
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [ext_mult]
  by_cases ht : t ∈ Icc (0:ℝ) (width k)
  · rw [indicator_of_mem ht]
    by_cases hs : (Fin.last n).insertNth (α:=fun _ => ℝ) t y ∈ simplex (n+1)
    · rw [extSimplex_of_mem _ hs,spike_value]
      simp only [Fin.insertNth_apply_same]
    rw [extSimplex_of_notMem h hs,mul_zero,mul_zero]
  rw [indicator_of_notMem ht]
  by_cases hs : (Fin.last n).insertNth (α:=fun _ => ℝ) t y ∈ simplex (n+1)
  · have hv := (mem_simplex_insertNth _ _ _).mp hs
    have ht' : width k ≤ t := le_of_not_ge fun he => ht ⟨hv.2.1,he⟩
    rw [extSimplex_of_mem _ hs,spike_value]
    simp only [Fin.insertNth_apply_same, pulse_zero ht',zero_mul]
  rw [extSimplex_of_notMem h hs,mul_zero]

lemma spike_row_bound (h : CSimplex (n+1)) (k : ℕ) (y : Vec n) :
    ‖extSimplex (integrated (spike n k*h)) y‖ ≤ 2*‖h‖ := by
  rw [spike_row]
  have hp := width_pos k
  have hr : (2/width k*‖h‖)*|width k-0|=2*‖h‖ := by
    rw [sub_zero,abs_of_pos hp]
    field_simp
  rw [← hr]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hp.le] at ht
  rw [norm_mul,Real.norm_of_nonneg (pulse_nonneg k t)]
  exact mul_le_mul (pulse_le k ht.1.le) (ext_bound h _) (norm_nonneg _) (by positivity)

theorem spike_weak (h : CSimplex (n+1)) :
    Tendsto (fun k => ∫ x, extSimplex (spike n k*h) x) atTop
      (𝓝 (∫ y, extSimplex (section0 h) y)) := by
  simp_rw [integrated_total (spike n _ * h)]
  apply tendsto_integral_of_dominated_convergence
    ((simplex n).indicator (fun _ => 2*‖h‖))
  · exact fun k => (extSimplex_integrable_vol _).aestronglyMeasurable
  · exact (integrableOn_const (volume_simplex_lt_top n).ne).integrable_indicator (simplex_measurableSet n)
  · intro k
    filter_upwards with y
    by_cases hy : y ∈ simplex n
    · rw [indicator_of_mem hy]
      exact spike_row_bound h k y
    rw [extSimplex_of_notMem _ hy,indicator_of_notMem hy,norm_zero]
  · have he := (ae_restrict_iff' (simplex_measurableSet n)).mp (simplex_ae_interior n)
    filter_upwards [he] with y hy
    by_cases hm : y ∈ simplex n
    · have hm' : 0 < 1-∑ j,y j := sub_pos.mpr (hy hm).2
      simp_rw [spike_row,ext_section]
      apply pulse_limit (b:=1-∑ j,y j) _ hm'
      apply (continuousOn_extSimplex h).comp
      · refine Continuous.continuousOn (continuous_pi ?_)
        intro j
        refine (Fin.last n).succAboveCases ?_ ?_ j
        · simpa only [Fin.insertNth_apply_same] using continuous_id'
        · intro l
          simp only [Fin.insertNth_apply_succAbove]
          exact continuous_const
      · exact fun t ht => (mem_simplex_insertNth _ _ _).mpr ⟨hm,ht⟩
    simp only [extSimplex_of_notMem _ hm, tendsto_const_nhds]


/-! A limit of quadratic forms on pairs of thin tests. The diagonal does not
need to converge. It suffices that it be bounded above and that the two
successive off-diagonal limits exist. -/

variable {E : Type*} [AddCommGroup E]

theorem nonneg_iterated_limit (b : E → E → ℝ)
    (hs : ∀ v w, b v w = b w v)
    (ha : ∀ v w u, b (v+w) u = b v u + b w u)
    (hp : ∀ v, 0 ≤ b v v)
    (u : ℕ → E) (L : ℕ → ℝ) {C a : ℝ}
    (hc : ∀ i, b (u i) (u i) ≤ C)
    (hL : ∀ i, Tendsto (fun j => b (u i) (u j)) atTop (𝓝 (L i)))
    (h : Tendsto L atTop (𝓝 a)) : 0 ≤ a := by
  by_contra! hneg
  let δ := -a/2
  have hd : 0 < δ := by unfold δ;linarith
  have h1 : ∀ᶠ i in atTop, L i < -δ :=
    h.eventually (gt_mem_nhds (show a < -δ by unfold δ; linarith))
  have he : ∀ n : ℕ, ∃ (v : E) (l : ℝ),
      b v v ≤ (n:ℝ)*(C+δ) - δ*n*((n:ℝ)-1) ∧ l ≤ -(n:ℝ)*δ ∧
      Tendsto (fun i => b v (u i)) atTop (𝓝 l) := by
    intro n
    induction n with
    | zero =>
      have hz (z : E) : b 0 z = 0 := by
        have h0 := ha 0 0 z
        rw [zero_add] at h0
        linarith
      exact ⟨0,0,by simp [hz],by simp,by simp only [hz]; exact tendsto_const_nhds⟩
    | succ n ih =>
      obtain ⟨v,l,hb,hl,ht⟩ := ih
      have hx : l < -(n:ℝ)*δ + δ/2 := by linarith
      obtain ⟨i,hi,hv⟩ := (h1.and (ht.eventually (gt_mem_nhds hx))).exists
      refine ⟨v+u i,l+L i,?_,?_,?_⟩
      · rw [ha,hs v (v+u i),hs (u i) (v+u i),ha,ha,hs (u i) v]
        push_cast
        linarith only [hb,hv,hc i]
      · push_cast
        linarith
      · simp_rw [ha]
        exact ht.add (hL i)
  obtain ⟨n,hn⟩ := exists_nat_gt (C/δ+2)
  have hc0 := (hp _).trans (hc 0)
  have hn0 : 0 < (n:ℝ) := by linarith [div_nonneg hc0 hd.le]
  have hq := (div_lt_iff₀ hd).mp (show C/δ < (n:ℝ)-2 by linarith)
  obtain ⟨v,l,hv,_⟩ := he n
  linarith only [hp v,hv,mul_lt_mul_of_pos_left hq hn0]

end
end XorOpenProblems.Charge

