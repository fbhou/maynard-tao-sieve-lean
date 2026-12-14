module

public import MaynardTaoAnalytic.EnergyRate

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded real multipliers on the simplex and scalar quadratic
forms. The weight is controlled only on the simplex. -/
variable {n : ℕ} {h k : Vec n → ℝ}

structure Test (h : Vec n → ℝ) : Prop where
  meas : Measurable h
  range : ∀ x ∈ simplex n, 0 ≤ h x ∧ h x ≤ 1

def E (f : L2Simplex n) (h : Vec n → ℝ) := ∫ x, h x * (f x)^2 ∂μSimplex n
def mix (f g : L2Simplex n) (h : Vec n → ℝ) := ∫ x, h x * (f x * g x) ∂μSimplex n
def ab (f g : L2Simplex n) (h : Vec n → ℝ) := ∫ x, h x * |f x * g x| ∂μSimplex n

variable (f g : L2Simplex n)

lemma Test.mul (hh : Test h) (hk : Test k) : Test (fun x => h x * k x) := by
  refine ⟨hh.meas.mul hk.meas,fun x hx => ?_⟩
  obtain ⟨ha,hb⟩ := hh.range x hx
  obtain ⟨hc,hd⟩ := hk.range x hx
  exact ⟨mul_nonneg ha hc,(mul_le_of_le_one_right ha hd).trans hb⟩

lemma Test.pow (hh : Test h) (p : ℕ) : Test (fun x => h x ^ p) := by
  refine ⟨hh.meas.pow_const _,fun x hx => ?_⟩
  obtain ⟨ha,hb⟩ := hh.range x hx
  exact ⟨pow_nonneg ha _,pow_le_one₀ ha hb⟩

lemma Test.sqrt (hh : Test h) : Test (fun x => √(h x)) := by
  refine ⟨Real.continuous_sqrt.measurable.comp hh.meas,fun x hx => ⟨Real.sqrt_nonneg _,?_⟩⟩
  simpa using Real.sqrt_le_sqrt (hh.range x hx).2

lemma Test.mem (hh : Test h) : MemLp (fun x => h x * f x) 2 (μSimplex n) := by
  refine (Lp.memLp f).mono (hh.meas.aestronglyMeasurable.mul
    (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hh.range x hx).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hh.range x hx).2

def Test.act (hh : Test h) (f : L2Simplex n) : L2Simplex n := (hh.mem f).toLp _

lemma Test.ae (hh : Test h) : (hh.act f : Vec n → ℝ) =ᵐ[μSimplex n] fun x => h x*f x :=
  MemLp.coeFn_toLp (hh.mem f)

lemma Test.ev_int (hh : Test h) : Integrable (fun x => h x*(f x)^2) (μSimplex n) := by
  have hi := (Lp.memLp f).integrable_sq
  refine hi.mono' (hh.meas.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (hh.range x hx).1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (hh.range x hx).2

lemma Test.mix_int (hh : Test h) : Integrable (fun x => h x*(f x*g x)) (μSimplex n) := by
  simp only [← mul_assoc]
  exact (hh.mem f).integrable_mul (Lp.memLp g)

lemma Test.ab_int (hh : Test h) : Integrable (fun x => h x * |f x*g x|) (μSimplex n) := by
  refine (hh.mix_int f g).abs.congr ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  rw [abs_mul,abs_of_nonneg (hh.range x hx).1]

lemma Test.pos (hh : Test h) : 0 ≤ E f h :=
  setIntegral_nonneg (simplex_measurableSet _) fun _ hx => mul_nonneg (hh.range _ hx).1 (sq_nonneg _)

lemma Test.ab_pos (hh : Test h) : 0 ≤ ab f g h :=
  setIntegral_nonneg (simplex_measurableSet _) fun _ hx => mul_nonneg (hh.range _ hx).1 (abs_nonneg _)

lemma Test.mono (hh : Test h) (hk : Test k) (hle : ∀ x ∈ simplex n,h x ≤ k x) :
    E f h ≤ E f k := by
  refine integral_mono_ae (hh.ev_int f) (hk.ev_int f) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  exact mul_le_mul_of_nonneg_right (hle x hx) (sq_nonneg _)

lemma Test.ab_mono (hh : Test h) (hk : Test k) (hle : ∀ x ∈ simplex n,h x ≤ k x) :
    ab f g h ≤ ab f g k := by
  refine integral_mono_ae (hh.ab_int f g) (hk.ab_int f g) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  exact mul_le_mul_of_nonneg_right (hle x hx) (abs_nonneg _)

lemma Test.mix_le (hh : Test h) : mix f g h ≤ ab f g h := by
  refine integral_mono_ae (hh.mix_int f g) (hh.ab_int f g) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (hh.range x hx).1

lemma Test.pair (hh : Test h) : mix f g h = ⟪hh.act f,g⟫ := by
  rw [mix,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.ae f] with x hx
  rw [Real.inner_apply,hx,mul_assoc]

lemma Test.symm (hh : Test h) : ⟪hh.act f,g⟫ = ⟪f,hh.act g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.ae f,hh.ae g] with x hx hy
  simp only [Real.inner_apply,hx,hy];ring

lemma Test.diag (hh : Test h) : ⟪hh.act f,f⟫ = E f h := by
  rw [← hh.pair];simp only [mix,E,sq]

lemma Test.norm (hh : Test h) : ‖hh.act f‖^2 = E f (fun x => (h x)^2) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,E]
  apply integral_congr_ae
  filter_upwards [hh.ae f] with x hx
  rw [Real.inner_apply,hx];ring

lemma Test.sqrt_norm (hh : Test h) : ‖hh.sqrt.act f‖^2 = E f h := by
  rw [hh.sqrt.norm,E,E]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
  rw [Real.sq_sqrt (hh.range x hx).1]

lemma Test.sqrt_pair (hh : Test h) : ⟪hh.sqrt.act f,hh.sqrt.act g⟫ = mix f g h := by
  rw [L2.inner_def,mix]
  apply integral_congr_ae
  filter_upwards [hh.sqrt.ae f,hh.sqrt.ae g,ae_restrict_mem (simplex_measurableSet n)] with x hx hy hz
  rw [Real.inner_apply,hx,hy]
  linear_combination f x*g x*Real.sq_sqrt (hh.range x hz).1

end
end MaynardTaoAnalytic.Moments
