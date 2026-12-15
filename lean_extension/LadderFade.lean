module

public import LadderPick

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating in the radius at a fixed output configuration. For
coordinate x, only length x, and only for x below the cutoff, is lost. -/
variable {n : ℕ} {a η R T w : ℝ} {F : Vec (n+1) → ℝ}

def faded (a η : ℝ) (F : Vec (n+1) → ℝ) : Vec (n+1) → ℝ :=
  fun x => (1-small a (x (Fin.last n))/η)*F x

def fade (a η : ℝ) (F : Vec (n+1) → ℝ) := marginal (faded a η F)

lemma faded_fit (hf : Fit T F) (ha : 0 ≤ a) (η : ℝ) : Fit T (faded a η F) := by
  have h := (small_bdd ha).comp (u:=fun x : Vec (n+1) => x (Fin.last n)) (measurable_pi_apply (Fin.last n))
  have h' := h.mul (BFn.const η⁻¹)
  simp only [←div_eq_mul_inv] at h'
  exact ⟨((BFn.const 1).sub h').mul hf.toBFn,fun _ h => hf.supp _ (right_ne_zero_of_mul h)⟩

lemma faded_row (F : Vec (n+1) → ℝ) (a η t : ℝ) (y : Vec n) :
    row (faded a η F) t y = (1-small a t/η)*row F t y := by
  simp only [row,slice,faded,Fin.insertNth_apply_same]

lemma kept_integrated (hf : Test T F) (ha : 0 ≤ a) (he : a ≤ η) (hp : 0 < η) (y : Vec n) :
    (∫ w in Icc (spent a y) (spent a y+η),marginal (keep a η w F) y) = η*fade a η F y := by
  let s := spent a y
  let f := fun p : ℝ × ℝ => row (keep a η p.1 F) p.2 y
  have hb : BFn f :=
    keep_bfn a η hf.toBFn measurable_fst
      (((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.measurable).comp
        (measurable_snd.prodMk measurable_const))
  have hi := hb.int ((volume.restrict (Icc s (s+η))).prod (volume.restrict (Icc 0 T)))
  simp_rw [fun (w : ℝ) => (hf.keep a η w).toFit.marg_eq]
  rw [integral_integral_swap hi,fade,(faded_fit hf.toFit ha η).marg_eq,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hj : Icc s (s+η) ∩ Icc (small a t+s) (small a t+s+η) =
      Icc (small a t+s) (s+η) := by
    ext w
    simp only [Set.mem_inter_iff,mem_Icc]
    have h₀ := small_pos a t
    constructor
    · exact fun h => ⟨h.2.1,h.1.2⟩
    rintro ⟨h₁,h₂⟩
    exact ⟨⟨by linarith,h₂⟩,h₁,by linarith⟩
  rw [faded_row]
  unfold row slice
  simp_rw [keep_point,spent_row]
  rw [setIntegral_indicator measurableSet_Icc,hj,setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [small_cap ha t])]
  field_simp
  ring

lemma interval_cs {s t : ℝ} (hs : s ≤ t) {f : ℝ → ℝ} (hf : BFn f) :
    (∫ w in Icc s t,f w)^2 ≤ (t-s)*(∫ w in Icc s t,f w^2) := by
  have hm := bochner_L2_cauchy_schwarz (u:=fun _ : ℝ => (1:ℝ)) (v:=f)
    (μ:=volume.restrict (Icc s t)) (integrable_const _)
    (hf.sq.intervalInt s t) (by simp only [one_mul];exact hf.intervalInt s t)
  simp only [one_mul,one_pow,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hs)] at hm
  have hh := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rwa [sq_abs,mul_pow,sq_sqrt (sub_nonneg.mpr hs),
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh

lemma fade_interval (hf : Test T F) (ha : 0 ≤ a) (he : a ≤ η) (hp : 0 < η) (y : Vec n) :
    η*(fade a η F y)^2 ≤ ∫ w in Icc (spent a y) (spent a y+η),marginal (keep a η w F) y^2 := by
  have hb : BFn (fun w => marginal (keep a η w F) y) :=
    (kept_marg_bdd hf a η).comp (u:=fun w => (w,y)) (measurable_id.prodMk measurable_const)
  have hh := interval_cs (s:=spent a y) (le_add_of_nonneg_right hp.le) hb
  rw [kept_integrated hf ha he hp,add_sub_cancel_left,mul_pow,sq η,mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ hp).mp hh

lemma fade_int (hf : Test T F) (ha : 0 ≤ a) (he : a ≤ η) (hp : 0 < η) :
    η*mass (fade a η F) ≤ ∫ w in Icc 0 (T+η),mass (marginal (keep a η w F)) := by
  unfold mass
  rw [integral_integral_swap (kept_marg_int hf a η 0 (T+η)),←integral_const_mul]
  have hz : Fit T (fade a η F) := (faded_fit hf.toFit ha η).marg
  refine integral_mono_ae (hz.square.const_mul η)
    (kept_marg_int hf a η 0 (T+η)).integral_prod_right ?_
  filter_upwards [(kept_marg_int hf a η 0 (T+η)).prod_left_ae] with y hy
  by_cases hm : fade a η F y = 0
  · rw [hm,zero_pow two_ne_zero,mul_zero];exact integral_nonneg fun _ => sq_nonneg _
  have hs := hz.supp y hm
  have hj : Icc (spent a y) (spent a y+η) ⊆ Icc 0 (T+η) :=
    Icc_subset_Icc (spent_pos _ _) (add_le_add_left ((spent_le a hs.1).trans hs.2) _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono hj le_rfl)
    (Eventually.of_forall fun w => sq_nonneg _) hy)
  exact fade_interval hf ha he hp y

end
end XorOpenProblems.Ladder
