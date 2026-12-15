module

public import LadderFade

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A variational inequality with a charge for the mean sum of the
coordinates below the cutoff. -/
variable {n : ℕ} {T R a η : ℝ} {F : Vec n → ℝ}

def paid (a : ℝ) (F : Vec n → ℝ) := ∫ x,spent a x*F x^2

lemma paid_integrable (hf : Fit T F) (ha : 0 ≤ a) :
    Integrable (fun x => spent a x*F x^2) :=
  hf.int ((spent_bdd n ha).mul hf.toBFn.sq) (fun x h => by simp [h])

lemma gate_cost (hf : Test T F) (ha : 0 ≤ a) (R η w : ℝ) :
    (R+w)*mass (keep a η w F) ≤
    (R+η)*mass (keep a η w F)+paid a (keep a η w F) := by

  have h := (hf.keep a η w).toFit
  rw [paid,mass,←integral_const_mul,←integral_const_mul,
    ←integral_add (h.square.const_mul _) (paid_integrable h ha)]
  refine integral_mono (h.square.const_mul _) ((h.square.const_mul _).add
    (paid_integrable h ha)) ?_
  intro x
  by_cases hx : keep a η w F x = 0
  · simp [hx]
  have hw := (keep_support hf hx).2.2
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (keep a η w F x))]

lemma paid_int (hf : Test T F) (ha : 0 ≤ a) (η s t : ℝ) :
    Integrable (fun p : ℝ × Vec n => spent a p.2*keep a η p.1 F p.2^2)
      ((volume.restrict (Icc s t)).prod volume) := by
  have hb := ((spent_bdd n ha).comp (u:=fun p : ℝ × Vec n => p.2) measurable_snd).mul
    (keep_bfn a η hf.toBFn measurable_fst measurable_snd).sq
  refine hb.extInt (MeasurableSet.univ.prod (scaledSimplex_measurableSet _ T)) ?_ ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (scaled_finite _ _)
  intro p hp
  exact ⟨trivial,(hf.keep a η p.1).supp p.2 (by simpa using right_ne_zero_of_mul hp)⟩

lemma paid_mean (hf : Test T F) (ha : 0 ≤ a) (he : 0 ≤ η) :
    (∫ w in Icc 0 (T+η),paid a (keep a η w F)) = η*paid a F := by
  unfold paid
  rw [integral_integral_swap (paid_int hf ha η 0 (T+η)),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : F x = 0
  · simp [keep_point,hx]
  have ht := hf.supp x hx
  have h := slab_scalar (spent a x*F x^2) (spent_pos a x) ((spent_le a ht.1).trans ht.2) he
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with w
  rw [keep_point]
  simp only [Set.indicator]
  split <;> simp

variable {G : Vec (n+1) → ℝ}

theorem radius_test (hf : Test T G) (ha : 0 ≤ a) (he : a ≤ η) (hp : 0 < η) (hr : 0 < R)
    (hs : ∀ x,G x ≠ 0 → (∑ i,x i) ≤ R+spent a x) :
    (↑(n+1:ℕ):ℝ)*mass (fade a η G) ≤ Mk_val (n+1)*((R+η)*mass G+paid a G) := by
  have hM := Mk_val_nonneg (n+1)
  have hx (w : ℝ) (hw : w ∈ Icc 0 (T+η)) :
      (↑(n+1:ℕ):ℝ)*mass (marginal (keep a η w G)) ≤
      Mk_val (n+1)*((R+η)*mass (keep a η w G)+paid a (keep a η w G)) := by
    have hk := hf.keep a η w
    have hd : Test (R+w) (keep a η w G) := by
      refine ⟨⟨hk.toBFn,fun x h => ⟨(hk.supp x h).1,?_⟩⟩,hk.sym,hk.pos⟩
      have hb := keep_support hf h
      have hn : G x ≠ 0 := by
        rw [keep_point,indicator_of_mem hb.2] at h
        exact h
      exact (hs x hn).trans (add_le_add_right hb.2.1 _)
    refine (hd.bound (add_pos_of_pos_of_nonneg hr hw.1)).trans ?_
    rw [mul_comm (R+w),mul_assoc]
    exact mul_le_mul_of_nonneg_left (gate_cost hf ha R η w) hM
  have hj : IntegrableOn (fun w => paid a (keep a η w G)) (Icc 0 (T+η)) :=
    (paid_int hf ha η 0 (T+η)).integral_prod_left
  have hi := setIntegral_mono_on
    ((kept_marg_mass_int hf a η 0 (T+η)).integrable.const_mul (↑(n+1:ℕ):ℝ))
    ((((keep_mass_int hf a η 0 (T+η)).integrable.const_mul (R+η)).add
      hj.integrable).const_mul (Mk_val (n+1)))
    measurableSet_Icc hx
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_const_mul,
    integral_add ((keep_mass_int hf a η 0 (T+η)).integrable.const_mul _)
    hj.integrable,integral_const_mul,keep_mass hf a hp.le,
    paid_mean hf ha hp.le] at hi
  have hu := (mul_le_mul_of_nonneg_left (fade_int hf ha he hp)
    (show 0 ≤ (↑(n+1:ℕ):ℝ) by positivity)).trans hi
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hu]

end
end XorOpenProblems.Ladder
