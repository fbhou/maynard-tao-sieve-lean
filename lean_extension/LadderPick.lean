module

public import LadderBand

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Select a single window in the ground state. On all but length a
of a window, integrating the last coordinate has exactly its old value. -/

variable {n : ℕ} {F : Vec (n+1) → ℝ} {T R a η w : ℝ}

lemma kept_full (F : Vec (n+1) → ℝ) (ha : 0 ≤ a) (y : Vec n)
    (hw : w ∈ Icc (spent a y+a) (spent a y+η)) :
    marginal (keep a η w F) y = marginal F y := by
  apply integral_congr_ae
  filter_upwards with t
  unfold row slice
  rw [keep_point,indicator_of_mem]
  rw [spent_row]
  exact ⟨by linarith [hw.1,small_cap ha t],by linarith [hw.2,small_pos a t]⟩

lemma kept_full_mass (hf : Test T F) (ha : 0 ≤ a) (he : a ≤ η) :
    (η-a)*mass (marginal F) ≤ ∫ w in Icc 0 (T+η),mass (marginal (keep a η w F)) := by
  unfold mass
  rw [integral_integral_swap (kept_marg_int hf a η 0 (T+η)),←integral_const_mul]
  refine integral_mono_ae (hf.marg.toFit.square.const_mul _)
    (kept_marg_int hf a η 0 (T+η)).integral_prod_right ?_
  filter_upwards [(kept_marg_int hf a η 0 (T+η)).prod_left_ae] with y hy
  by_cases hm : marginal F y = 0
  · rw [hm,zero_pow two_ne_zero,mul_zero];exact integral_nonneg fun _ => sq_nonneg _
  have hs := hf.marg.supp y hm
  have hj : Icc (spent a y+a) (spent a y+η) ⊆ Icc 0 (T+η) :=
    Icc_subset_Icc (add_nonneg (spent_pos _ _) ha)
      (add_le_add_left ((spent_le a hs.1).trans hs.2) _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono hj le_rfl)
    (Eventually.of_forall fun w => sq_nonneg _) hy)
  have hr : (∫ w in Icc (spent a y+a) (spent a y+η),marginal (keep a η w F) y^2)
      = ∫ _w in Icc (spent a y+a) (spent a y+η),marginal F y^2 :=
    setIntegral_congr_fun measurableSet_Icc (fun w hw => congrArg (·^2) (kept_full F ha y hw))
  rw [hr,setIntegral_const,
      smul_eq_mul,Measure.real,Real.volume_Icc,add_sub_add_left_eq_sub,ENNReal.toReal_ofReal
      (sub_nonneg.mpr he)]


structure Windowed (T a η w : ℝ) (F : Vec (n+1) → ℝ) : Prop extends Test T F where
  index : w ∈ Icc 0 (T+η)
  band : ∀ x,F x ≠ 0 → w ∈ Icc (spent a x) (spent a x+η)
  live : 0 < mass F
  strong : (η-2*a)*T^2*mass F ≤ η*((↑(n+1:ℕ):ℝ)*mass (marginal F))

theorem select_window (ht : T = Mk_val (n+1)) (hp : 0 < T) (ha : 0 < a) (he : a ≤ η) :
    ∃ w F, Windowed (n:=n) T a η w F := by
  obtain ⟨f,hf,hm,hv⟩ := dilate_top hp n
  rw [←ht,←sq] at hv
  by_contra! hn
  have hr (w : ℝ) (hw : w ∈ Icc 0 (T+η)) :
      η*((↑(n+1:ℕ):ℝ)*mass (marginal (keep a η w f))) ≤ (η-2*a)*T^2*mass (keep a η w f) := by
    have hk := hf.keep a η w
    by_cases hz : 0 < mass (keep a η w f)
    · exact le_of_not_ge (fun h => hn w _ ⟨hk,hw,fun _ hx => (keep_support hf hx).2,hz,h⟩)
    have h0 := le_antisymm (not_lt.mp hz) (mass_pos _)
    have hb := hk.bound hp
    rw [h0,mul_zero] at hb ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (ha.le.trans he) hb
  have hi := setIntegral_mono_on
    (((kept_marg_mass_int hf a η 0 (T+η)).integrable.const_mul (↑(n+1:ℕ):ℝ)).const_mul η)
    ((keep_mass_int hf a η 0 (T+η)).integrable.const_mul ((η-2*a)*T^2)) measurableSet_Icc hr
  rw [integral_const_mul,integral_const_mul,integral_const_mul,keep_mass hf a (ha.le.trans he)] at hi
  have hu := mul_le_mul_of_nonneg_left (kept_full_mass hf ha.le he)
    (show 0 ≤ (↑(n+1:ℕ):ℝ) by positivity)
  rw [mul_left_comm,hv] at hu
  have hl := (mul_le_mul_of_nonneg_left hu (ha.le.trans he)).trans hi
  linarith only [hl,show 0 < a*η*T^2*mass f from
    mul_pos (mul_pos (mul_pos ha (ha.trans_le he)) (by positivity)) hm]

end
end XorOpenProblems.Ladder
