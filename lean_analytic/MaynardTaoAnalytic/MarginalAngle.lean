module

public import MaynardTaoAnalytic.RateDeletion

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A quantitative angle between a full and a truncated marginal.
The loss is quadratic in the ratio of the two error norms. -/

open Finset
variable {n : ℕ} {F : Vec (n+1) → ℝ} {L : ℝ}

def power {r : ℕ} (F : Vec r → ℝ) := ∑ i, energy i F
def radiusNorm {r : ℕ} (F : Vec r → ℝ) := √(mass F)
def overlap (F : Vec (n+1) → ℝ) (G : Vec n → ℝ) := ∫ x,marginal F x*G x
def angleError (L : ℝ) := 4000*log L/L^2

lemma Regular.power_eq (hf : Regular F) : power F = quotient hf.trial.lift := by
  rw [quotient_raw hf.trial]
  exact sum_congr rfl fun _ _ => hf.trial.energy_J _

lemma Regular.power_le {F : Vec n → ℝ} (hf : Regular F) :
    power F ≤ Mk_val n * mass F := hf.trial.total

lemma Regular.inner {F G : Vec n → ℝ} (hf : Regular F) (hg : Regular G) :
    (∫ x,F x*G x) = ⟪hf.trial.lift,hg.trial.lift⟫ := by
  rw [L2.inner_def,← integral_indicator (simplex_measurableSet _)]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp hf.trial.ae,
    (ae_restrict_iff' (simplex_measurableSet _)).mp hg.trial.ae] with x hx hy
  by_cases h : x ∈ simplex n
  · rw [Set.indicator_of_mem h,Real.inner_apply,hx h,hy h]
  rw [Set.indicator_of_notMem h,not_ne_iff.mp (mt (hf.supp x) h),zero_mul]

lemma Regular.inner_int {F G : Vec n → ℝ} (hf : Regular F) (hg : Regular G) :
    Integrable (fun x => F x*G x) volume := by
  have hm (F : Vec n → ℝ) (h : Regular F) : MemLp F 2 volume :=
    (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).mpr h.trial.sq
  exact (hm F hf).integrable_mul (hm G hg)

lemma Regular.norm_eq {F : Vec n → ℝ} (hf : Regular F) :
    radiusNorm F = ‖hf.trial.lift‖ := by
  rw [radiusNorm,mass,← hf.trial.norm,Real.sqrt_sq (norm_nonneg _)]

lemma mass_norm {r : ℕ} (F : Vec r → ℝ) : radiusNorm F ^ 2 = mass F :=
  Real.sq_sqrt (mass_pos _)

lemma Sym.power (h : Sym F) (hf : Regular F) :
    Rates.power F = ((n+1:ℕ):ℝ) * mass (marginal F) := by
  have he (i) : energy i F = mass (marginal F) := by
    rw [hf.trial.energy_J,J_func,mass]
    simp only [marginal,T_op,hf.trial.extended,h.insert i]
  rw [Rates.power,sum_congr rfl (fun i _ => he i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma Sym.loss (hf : Sym F) (hr : Regular F) (L : ℝ) (i : Fin (n+1)) :
    Rates.loss i L F = Rates.loss 0 L F := by
  simp only [Rates.loss,trunc,T_op,hr.trial.extended,hf.insert i]

lemma loss_formula (hf : Regular F) (L : ℝ) :
    loss 0 L F = radiusNorm (V (width L) F)^2 -
      2*cutoffFrac L * overlap F (V (width L) F) + (cutoffFrac L)^2 * radiusNorm (marginal F)^2 := by
  let g := V (width L) F
  let h := marginal F
  let a := cutoffFrac L
  have hg : Regular g := hf.v_good _
  have hh : Regular h := hf.marginal_good
  have hi := hh.inner_int hg
  have hm : Integrable (fun x => g x ^ 2 - 2*a*(h x*g x)) volume :=
    hg.trial.sq.sub (hi.const_mul _)
  rw [mass_norm,mass_norm]
  change (∫ y,(g y-a*h y)^2) = mass g - 2*a*(∫ x,h x*g x)+a^2*mass h
  simp_rw [show ∀ x, (g x-a*h x)^2 = g x^2 - 2*a*(h x*g x)+a^2*h x^2 by intros;ring]
  rw [integral_add hm (hh.trial.sq.const_mul _),integral_sub hg.trial.sq (hi.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

lemma marginal_error (hf : UnitTrial F) (hL : 16 ≤ L)
    (hne : (↑(n+1:ℕ):ℝ) ≤ exp L) (hbig : L^7 ≤ exp L)
    (hb : 0 < shortLog L)
    (hq : L-3 ≤ power F) (hd : Mk_val (n+1)-power F ≤ 1/(16*L^3)) :
    loss 0 L F ≤ angleError L * radiusNorm (marginal F)^2 := by
  have hr := hf.toRegular
  have hu := marginal_budget hr.trial hL hne hbig hb hf.norm (hr.power_eq ▸ hq) (hr.power_eq ▸ hd)
  rw [sum_congr rfl (fun i _ => hf.sym.loss hr L i),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hu
  have hl0 : 0 < L := by linarith
  have hl : 0 ≤ log L := log_nonneg (by linarith)
  rw [mass_norm]
  apply le_of_mul_le_mul_left _ (show 0 < (↑(n+1:ℕ):ℝ) by positivity)
  rw [mul_left_comm,← hf.sym.power hr]
  refine hu.trans ?_
  unfold angleError longLog
  have hq' : 0 ≤ power F := by linarith
  have hrate : 7/(L+1)*200 ≤ 4000/L^2 * power F := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hq hl0.le]
  simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hrate hl

lemma angle_algebra {a b c p e : ℝ} (ha : 3/4 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (he : 0 ≤ e) (he' : e ≤ 1/16) (hp : p ≤ b*c)
    (h : b^2-2*a*p+a^2*c^2 ≤ e*c^2) :
    c/2 ≤ b ∧ (1-2*e)*c ≤ b⁻¹*p := by
  have ha0 : 0 < a := by linarith
  have hr : (b-a*c)^2 ≤ c^2/16 := by
    linarith [mul_le_mul_of_nonneg_left hp ha0.le,
      mul_le_mul_of_nonneg_right he' (sq_nonneg c)]
  have h₀ : c/2 ≤ b := by
    by_contra! hbad
    have h₁ : b-a*c < -(c/4) := by linarith [mul_le_mul_of_nonneg_right ha hc.le]
    nlinarith
  refine ⟨h₀,?_⟩
  have hb0 : 0 < b := by linarith
  rw [inv_mul_eq_div,le_div_iff₀ hb0]
  have h₁ : c ≤ 4*a*b := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg he hc.le)
  apply le_of_mul_le_mul_left _ ha0
  linarith [sq_nonneg (b-a*c)]

def nextTrial (L : ℝ) (F : Vec (n+1) → ℝ) : Vec n → ℝ :=
  fun x => (radiusNorm (V (width L) F))⁻¹ * V (width L) F x

def Zone (L : ℝ) : Prop :=
  16 ≤ L ∧ L^7 ≤ exp L ∧ 0 < shortLog L ∧ 3/4 ≤ cutoffFrac L ∧ angleError L ≤ 1/16

lemma Zone.pos (hl : Zone L) : 0 < L := by linarith [hl.1]
lemma Zone.error (hl : Zone L) : 0 ≤ angleError L :=
  div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith [hl.1]))) (sq_nonneg _)

theorem marginal_alignment (hf : UnitTrial F) (hL : Zone L)
    (hne : (↑(n+1:ℕ):ℝ) ≤ exp L) (hq : L-3 ≤ power F)
    (hd : Mk_val (n+1)-power F ≤ 1/(16*L^3)) :
    let c := radiusNorm (marginal F)
    let b := radiusNorm (V (width L) F)
    0 < c ∧ c/2 ≤ b ∧ UnitTrial (nextTrial L F) ∧
      (1-2*angleError L)*c ≤ overlap F (nextTrial L F) := by
  intro c b
  have hr := hf.toRegular
  have hg := hr.v_good (width L)
  have hh := hr.marginal_good
  have hq0 : 0 < power F := by linarith [hL.1]
  rw [hf.sym.power hr] at hq0
  have hc : 0 < c := Real.sqrt_pos.mpr (pos_of_mul_pos_right hq0 (Nat.cast_nonneg _))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h := marginal_error hf hL.1 hne hL.2.1 hL.2.2.1 hq hd
  rw [loss_formula hr] at h
  have hp : overlap F (V (width L) F) ≤ b*c := by
    unfold b c
    rw [overlap,hh.inner hg,hg.norm_eq,hh.norm_eq,mul_comm]
    exact real_inner_le_norm _ _
  obtain ⟨h₀,h₁⟩ := angle_algebra hL.2.2.2.1 hb hc hL.error hL.2.2.2.2 hp h
  have hb' : 0 < b := by linarith
  refine ⟨hc,h₀,⟨hg.scale (inv_pos.mpr hb').le,?_,?_⟩,?_⟩
  · intro x σ;unfold nextTrial;rw [hf.sym.V _ _ σ]
  · change (∫ x,(b⁻¹ * V (width L) F x)^2) = 1
    simp_rw [mul_pow,integral_const_mul]
    change (b⁻¹)^2 * mass (V (width L) F) = 1
    rw [← mass_norm,inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hb'.ne')
  · unfold overlap nextTrial
    simp_rw [mul_left_comm (marginal F _) (radiusNorm _)⁻¹,integral_const_mul]
    exact h₁

end
end MaynardTaoAnalytic.Rates
