module

public import MaynardTaoAnalytic.WeightedRadius
public import MaynardTaoAnalytic.RadiusEnclosures
public import MaynardTaoAnalytic.ImplicitFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! A lower bound for the simplex sieve with positive weights, followed by
an explicit lower bound for the same asymptotic constant as in Paper IV.
The proof uses a compactly supported trial and analytic integrals.
-/
namespace XorOpenProblems.Tilt
open MaynardTaoAnalytic Real Filter MeasureTheory
open MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical
open scoped Classical RealInnerProductSpace
noncomputable section
open Set Topology

section TiltMoments


/-! A linear factor in the slack and a matching factor on each coordinate. -/

def slope : ℝ := 35 / 74
def budget : ℝ := 97 / 37
def shape (x : ℝ) : ℝ := 1 + slope*x
def slack (s : ℝ) : ℝ := 2 + 5*s
def overlap (s t : ℝ) : ℝ := 74 + 35*(s+t) + 25*s*t
def retained (L : ℝ) : ℝ := 1 - 2*(1+L)^2 * exp (-L)
def gain (a : ℝ) := (1-slope*a)^2 * radiusE a + 2*slope + slope^2*(1-a)

lemma shape_pos {x : ℝ} (hx : 0 ≤ x) : 0 < shape x := by
  unfold shape slope
  positivity

lemma slack_pos {s : ℝ} (hs : 0 ≤ s) : 0 < slack s := by
  unfold slack
  positivity

lemma retained_limit : Tendsto retained atTop (𝓝 1) := by
  have h₀ := Real.tendsto_exp_neg_atTop_nhds_zero
  have h₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₂ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := ((h₀.add (h₁.const_mul 2)).add h₂).const_mul 2
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  norm_num at ht
  exact ht.congr fun x => by unfold retained; ring

lemma overlap_le {t x L : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hL : 0 ≤ L) :
    74 * retained L * (shape t * shape x) ≤
      overlap t x - exp (-L)*overlap (t+L) (x+L) := by
  have ha : 74*(shape t*shape x) ≤ overlap t x := by
    rw [← sub_nonneg]
    unfold shape slope overlap
    ring_nf
    positivity
  have hb : overlap (t+L) (x+L) ≤ 148*(1+L)^2*(shape t*shape x) := by
    rw [← sub_nonneg]
    unfold shape slope overlap
    ring_nf
    positivity
  unfold retained
  linarith only [ha,mul_le_mul_of_nonneg_left hb (exp_pos (-L)).le]

lemma slack_integral {L t x : ℝ} (hL : 0 ≤ L) :
    (∫ s in Icc t (t+L), exp (-s)*slack s*slack (s+x-t)) =
      exp (-t)*(overlap t x - exp (-L)*overlap (t+L) (x+L)) := by
  have hd (s : ℝ) : HasDerivAt
      (fun y => -exp (-y)*overlap y (y+x-t)) (exp (-s)*slack s*slack (s+x-t)) s := by
    have i := hasDerivAt_id' s
    have j := (i.add_const x).sub_const t
    have h := (((i.add j).const_mul 35).const_add 74).add ((i.const_mul 25).mul j)
    unfold overlap slack
    convert i.neg.exp.neg.mul h using 1; simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]; ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (le_add_of_nonneg_right hL)]
  have hc : Continuous (fun s : ℝ => exp (-s)*slack s*slack (s+x-t)) := by
    unfold slack; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _),neg_add,exp_add]
  unfold overlap
  ring

private def costTail (X s : ℝ) : ℝ :=
  25*s^3 + (95+25*X)*s^2 + (194+70*X)*s + 194 + 74*X

lemma cost_bound {L X : ℝ} (hL : 0 ≤ L) (hX : 0 ≤ X) :
    (∫ s in Icc (0:ℝ) (2*L), exp (-s)*(slack s)^2*(s+X)) ≤
      74*(budget+X) := by
  have hd (x : ℝ) : HasDerivAt (fun s => -exp (-s)*costTail X s)
      (exp (-x)*(slack x)^2*(x+X)) x := by
    have i := hasDerivAt_id' x
    have h := (((((i.pow 3).const_mul 25).add
      ((i.pow 2).const_mul (95+25*X))).add (i.const_mul (194+70*X))).add_const 194).add_const (74*X)
    unfold costTail slack
    convert i.neg.exp.neg.mul h using 1; simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]; ring
  have hc : Continuous (fun s : ℝ => exp (-s)*(slack s)^2*(s+X)) := by
    unfold slack; fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*L),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _),neg_zero,exp_zero]
  have hp : 0 ≤ exp (-(2*L))*costTail X (2*L) := by unfold costTail; positivity
  unfold budget
  have h0 : costTail X 0 = 194+74*X := by unfold costTail; ring
  rw [h0]
  linarith

end TiltMoments

section TiltStrip


/-! Integrate a matching factor on each truncated strip. -/
variable {a L x t : ℝ}

def curve (a t : ℝ) := exp (-t) * shape t ^ 2 / (a+t)
def score (a L : ℝ) := ∫ t in Icc (0 : ℝ) L, curve a t

lemma curve_int (ha : 0 < a) (L : ℝ) :
    IntegrableOn (curve a) (Icc 0 L) volume := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  exact (show Continuous (fun t : ℝ => exp (-t) * shape t ^ 2) by
    unfold shape; fun_prop).continuousOn.div (by fun_prop)
      (fun t ht => (add_pos_of_pos_of_nonneg ha ht.1).ne')

lemma score_limit (ha : 0 < a) : Tendsto (score a) atTop (𝓝 (gain a)) := by
  let q : ℝ → ℝ := fun t => 2*slope + slope^2*(1+t-a)
  have hd (x : ℝ) : HasDerivAt (fun t => -exp (-t)*q t)
      (exp (-x)*(2*slope + slope^2*(x-a))) x := by
    have i := hasDerivAt_id' x
    have h := ((((i.const_add 1).sub_const a).const_mul (slope^2)).const_add (2*slope))
    unfold q
    convert i.neg.exp.neg.mul h using 1; simp only [Pi.neg_apply]; ring
  have hc : Continuous (fun x : ℝ => exp (-x)*(2*slope + slope^2*(x-a))) := by fun_prop
  have he : Tendsto (fun L : ℝ => exp (-L)*q L) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (q 0)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul_const (slope^2))
    norm_num at h
    exact h.congr fun z => by unfold q; ring
  have hlim := ((Radial.truncE_limit ha).const_mul ((1-slope*a)^2)).add
    ((tendsto_const_nhds (x:=q 0)).sub he)
  rw [sub_zero, show (1-slope*a)^2 * radiusE a + q 0 = gain a by unfold q gain; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with L hL
  have hp : (∫ t in Icc (0:ℝ) L, exp (-t)*(2*slope + slope^2*(t-a))) =
      q 0 - exp (-L)*q L := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hc.intervalIntegrable _ _), neg_zero, exp_zero]
    ring
  have hE : IntegrableOn (fun t : ℝ => exp (-t)/(a+t)) (Icc 0 L) volume :=
    (show Continuous (fun t : ℝ => exp (-t)) by fun_prop).continuousOn.div (by fun_prop)
      (s := Icc 0 L) (fun _ ht => (add_pos_of_pos_of_nonneg ha ht.1).ne') |>.integrableOn_compact isCompact_Icc
  rw [Radial.truncE, score, ← hp, ← integral_const_mul, ← integral_add
    (hE.const_mul _) (hc.continuousOn.integrableOn_compact isCompact_Icc)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have ht' := add_pos_of_pos_of_nonneg ha ht.1
  unfold curve shape
  field_simp
  ring

def strip (a x L s t : ℝ) :=
  (Icc t (t+L)).indicator
    (fun u => exp (-u)*slack u*slack (u+x-t)*(shape t/((a+t)*shape x))) s

lemma strip_int (ha : 0 < a) (hx : 0 ≤ x) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => strip a x L p.1 p.2)
      ((volume.restrict (Icc (0:ℝ) (2*L))).prod (volume.restrict (Icc (0:ℝ) L))) := by
  rw [Measure.prod_restrict]
  let S := {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ p.2+L}
  have hs : MeasurableSet S := (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.add_const L))
  let f := fun p : ℝ × ℝ =>
    exp (-p.1)*slack p.1*slack (p.1+x-p.2)*(shape p.2/((a+p.2)*shape x))
  have hi : IntegrableOn f (Icc (0:ℝ) (2*L) ×ˢ Icc (0:ℝ) L) volume := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have h : Continuous shape := by unfold shape; fun_prop
    have g : Continuous slack := by unfold slack; fun_prop
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun p hp => (mul_pos (add_pos_of_pos_of_nonneg ha hp.2.1) (shape_pos hx)).ne'
  exact hi.integrable.indicator hs

lemma strip_column (ha : 0 < a) (hx : 0 ≤ x) (ht : t ∈ Icc (0:ℝ) L) :
    74 * retained L * curve a t ≤ ∫ s in Icc (0:ℝ) (2*L), strip a x L s t := by
  have hL := ht.1.trans ht.2
  have htx := add_pos_of_pos_of_nonneg ha ht.1
  have hpx := shape_pos hx
  have hpt := shape_pos ht.1
  have he : Icc t (t+L) ⊆ Icc (0:ℝ) (2*L) := Icc_subset_Icc ht.1 (by linarith [ht.2])
  unfold strip
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr he,
      integral_mul_const,slack_integral hL]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (overlap_le ht.1 hx hL) (exp_pos (-t)).le)
    (by positivity : 0 ≤ shape t/((a+t)*shape x)))
  unfold curve
  apply le_of_eq
  field_simp

lemma strip_bound (ha : 0 < a) (hx : 0 ≤ x) (L : ℝ) :
    74 * retained L * score a L ≤
       ∫ s in Icc (0:ℝ) (2*L), ∫ t in Icc (0:ℝ) L, strip a x L s t := by
  have hi := strip_int ha hx L
  rw [integral_integral_swap hi, score, ← integral_const_mul]
  exact setIntegral_mono_on ((curve_int ha L).const_mul _) hi.integral_prod_right
    measurableSet_Icc fun _ ht => strip_column ha hx ht

end TiltStrip

section TiltTrial


/-! A product trial with the slack factor and the matching coordinate factors. -/
open MaynardTaoAnalytic.Radial (box full)
variable {n : ℕ} {a : Vec n} {L : ℝ} {x : Vec n}

def product (a x : Vec n) : ℝ := ∏ i, shape (x i)/(a i+x i)
def trial (a : Vec n) (L : ℝ) : State n :=
  (full n L).indicator (fun z => exp (-rad z/2)*slack z.1*product a z.2)

lemma product_pos (ha : ∀ i, 0 < a i) (hx : x ∈ box n L) : 0 < product a x :=
  Finset.prod_pos fun i _ => div_pos (shape_pos (hx.1 i)) (add_pos_of_pos_of_nonneg (ha i) (hx.1 i))

lemma trial_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) (2*L)) (hx : x ∈ box n L) :
    trial a L (s,x) = exp (-rad (s,x)/2)*slack s*product a x :=
  indicator_of_mem (show (s,x) ∈ full n L from ⟨hs,hx⟩) _

lemma trial_pos (ha : ∀ i,0 < a i) (L : ℝ) (z : Space n) :
    0 ≤ trial a L z := by
  unfold trial
  by_cases h : z ∈ full n L
  · rw [indicator_of_mem h]
    exact (mul_pos (mul_pos (exp_pos _) (slack_pos h.1.1)) (product_pos ha h.2)).le
  rw [indicator_of_notMem h]

lemma trial_good (ha : ∀ i,0 < a i) (hL : 0 ≤ L) :
    Good ((n+2:ℝ)*L) (trial a L) := by
  have hu (z : Space n) (h : trial a L z ≠ 0) : z ∈ full n L := by
    by_contra hz
    exact h (indicator_of_notMem hz _)
  have hb : 0 ≤ slack (2*L) * ∏ i,shape L/a i :=
    (mul_pos (slack_pos (by positivity : 0 ≤ 2*L))
      (Finset.prod_pos fun i _ => div_pos (shape_pos hL) (ha i))).le
  refine ⟨?_,⟨_,hb,?_⟩,?_⟩
  · unfold trial
    apply Measurable.indicator _ (measurableSet_Icc.prod measurableSet_Icc)
    unfold product slack shape rad
    fun_prop
  · intro z
    by_cases h : z ∈ full n L
    · rw [abs_of_nonneg (trial_pos ha _ _),trial,indicator_of_mem h]
      have hr : 0 ≤ rad z := add_nonneg h.1.1 (Finset.sum_nonneg fun i _ => h.2.1 i)
      refine mul_le_mul ?_ ?_ (product_pos ha h.2).le (slack_pos (by positivity)).le
      · refine (mul_le_of_le_one_left (slack_pos h.1.1).le
          (exp_le_one_iff.mpr (by linarith : -rad z / 2 ≤ 0))).trans ?_
        unfold slack
        linarith [h.1.2]
      · refine finset_prod_le_prod_nonneg Finset.univ
          (fun i _ => (div_pos (shape_pos (h.2.1 i)) (add_pos_of_pos_of_nonneg (ha i) (h.2.1 i))).le) ?_
        intro i _
        refine div_le_div₀ (shape_pos hL).le ?_ (ha i) (le_add_of_nonneg_right (h.2.1 i))
        unfold shape slope
        linarith [show z.2 i ≤ L from h.2.2 i]
    rw [trial,indicator_of_notMem h,abs_zero]
    exact hb
  · intro z h
    obtain ⟨hs,hx⟩ := hu z h
    refine ⟨hs.1,hx.1,?_⟩
    have hsum : ∑ i,z.2 i ≤ ∑ _i : Fin n,L := Finset.sum_le_sum fun i _ => hx.2 i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    unfold rad
    linarith [hs.2]

lemma radius_pos (ha : ∀ i,0 < a i) (hL : 0 < L) :
    0 < pair (trial a L) (R (trial a L)) := by
  let f := trial a L
  have hf := trial_good ha hL.le
  have hp : 0 ≤ fun z => f z * R f z := by
    intro z
    by_cases h : f z = 0
    · simp [h]
    have hh := hf.supp z h
    exact mul_nonneg (trial_pos ha _ _) (mul_nonneg (add_nonneg hh.1 hh.sum) (trial_pos ha _ _))
  rw [pair,integral_pos_iff_support_of_nonneg hp (hf.mul hf.R).int]
  have hu : Ioc (0:ℝ) L ×ˢ box n L ⊆ Function.support (fun z => f z*R f z) := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    have hs' : s ∈ Icc (0:ℝ) (2*L) := ⟨hs.1.le,by linarith [hs.2]⟩
    have hr : 0 < rad (s,y) := add_pos_of_pos_of_nonneg hs.1 (Finset.sum_nonneg fun i _ => hy.1 i)
    have hv : 0 < f (s,y) := by
      unfold f
      rw [trial_eq hs' hy]
      exact mul_pos (mul_pos (exp_pos _) (slack_pos hs.1.le)) (product_pos ha hy)
    exact (mul_pos hv (mul_pos hr hv)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hu)
  have he : box n L = Set.pi Set.univ (fun _ : Fin n => Icc (0:ℝ) L) := by
    ext y
    simp [Radial.box,Pi.le_def]
  rw [Measure.volume_eq_prod,Measure.prod_prod,he,volume_pi_pi,Real.volume_Ioc]
  simp only [Real.volume_Icc,sub_zero]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hL).ne'
    (Finset.prod_ne_zero_iff.mpr fun _ _ => (ENNReal.ofReal_pos.mpr hL).ne')

lemma product_update (ha : ∀ i,0 < a i) (hx : x ∈ box n L) (i : Fin n) (t : ℝ) :
    product a (Function.update x i t) =
    product a x*(a i+x i)*(shape t/((a i+t)*shape (x i))) := by
  have hpx := shape_pos (hx.1 i)
  have ht := add_pos_of_pos_of_nonneg (ha i) (hx.1 i)
  unfold product
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => shape (x j)/(a j+x j)) (Finset.mem_univ i),
      Function.update_self]
  rw [show (∏ j ∈ Finset.univ.erase i,shape (Function.update x i t j)/(a j+Function.update x i t j)) =
      ∏ j ∈ Finset.univ.erase i,shape (x j)/(a j+x j) from
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]]
  by_cases h : a i+t = 0
  · simp [h]
  field_simp

def weight (a x : Vec n) := exp (-(∑ i,x i)) * product a x ^ 2
lemma weight_nonneg (a x : Vec n) : 0 ≤ weight a x :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

lemma line_test (ha : ∀ i,0 < a i) (hx : x ∈ box n L) (i : Fin n)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) (2*L)) (ht : t ∈ Icc (0:ℝ) L) :
    weight a x * (a i+x i) * strip (a i) (x i) L s t ≤
      trial a L (s,x)*trial a L (move i (s,x) t) := by
  by_cases h : s ∈ Icc t (t+L)
  · have hy : Function.update x i t ∈ box n L := by
      constructor
      · intro j
        by_cases he : j = i
        · subst j;simpa using ht.1
        rw [Function.update_of_ne he];exact hx.1 _
      intro j
      by_cases he : j = i
      · subst j;simpa using ht.2
      rw [Function.update_of_ne he];exact hx.2 _
    have hv : move i (s,x) t ∈ full n L := by
      refine ⟨?_,hy⟩
      change s+x i-t ∈ Icc (0:ℝ) (2*L)
      constructor <;>linarith [h.1,h.2,show 0 ≤ x i from hx.1 i,show x i ≤ L from hx.2 i]
    rw [strip,indicator_of_mem h,trial_eq hs hx,trial,indicator_of_mem hv,rad_move]
    change _ ≤ _ * (exp _ * slack (s+x i-t) * product a (Function.update x i t))
    rw [product_update ha hx]
    have he : exp (-rad (s,x)/2)^2 = exp (-(∑ i,x i))*exp (-s) := by
      rw [sq,← exp_add,← exp_add]
      congr 1
      unfold rad
      ring
    apply le_of_eq
    unfold weight
    linear_combination
      -(slack s*slack (s+x i-t)*product a x^2*(a i+x i)*
        (shape t/((a i+t)*shape (x i)))) * he
  rw [strip,indicator_of_notMem h,mul_zero]
  exact mul_nonneg (trial_pos ha _ _) (trial_pos ha _ _)

end TiltTrial

section TiltScore


/-! The lower bound at arbitrary positive costs with common sum 97/37. -/
open MaynardTaoAnalytic.Radial (box full move_int good_section sectionPair bound_by_sections)
variable {n : ℕ} {a : Vec n} {L : ℝ} {x : Vec n}

lemma section_lower (ha : ∀ i,0 < a i) (hx : x ∈ box n L) (i : Fin n) :
    weight a x * (a i+x i) * (74*retained L*score (a i) L) ≤
      sectionPair (trial a L) (K i (trial a L)) x := by
  have hL : 0 ≤ L := (hx.1 i).trans (hx.2 i)
  have hf := trial_good ha hL
  have h₀ := trial_pos ha L
  have hi := strip_int (ha i) (hx.1 i) L
  have hg := good_section (hf.mul (hf.K i)) x
  refine (mul_le_mul_of_nonneg_left (strip_bound (ha i) (hx.1 i) L)
    (mul_nonneg (weight_nonneg a x) (add_nonneg (ha i).le (hx.1 i)))).trans ?_
  rw [sectionPair,← integral_const_mul]
  have hp : 0 ≤ᵐ[volume] fun s : ℝ => trial a L (s,x)*K i (trial a L) (s,x) :=
    Eventually.of_forall fun s => mul_nonneg (h₀ _) (K_nonneg i h₀ _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=Icc (0:ℝ) (2*L))) hp hg)
  refine integral_mono_ae (hi.integral_prod_left.const_mul _) hg.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,hi.prod_right_ae] with s hs ht
  have hn : 0 ≤ s ∧ 0 ≤ x i := ⟨hs.1,hx.1 i⟩
  rw [K,ite_eq_left hn,← integral_const_mul,← integral_const_mul]
  have hc := (move_int hf i (s,x)).const_mul (trial a L (s,x))
  have hp' : 0 ≤ᵐ[volume] fun t => trial a L (s,x)*trial a L (move i (s,x) t) :=
    Eventually.of_forall fun t => mul_nonneg (h₀ _) (h₀ _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=Icc (0:ℝ) L)) hp' hc)
  exact setIntegral_mono_on (ht.const_mul _) hc.integrableOn measurableSet_Icc
    (fun _ h => line_test ha hx i hs h)

lemma radius_cost (a : Vec n) (hL : 0 ≤ L) (hx : x ∈ box n L) :
    sectionPair (trial a L) (R (trial a L)) x ≤ weight a x * (74*(budget+∑ i,x i)) := by
  have he : sectionPair (trial a L) (R (trial a L)) x =
      weight a x * (∫ s in Icc (0:ℝ) (2*L), exp (-s)*(slack s)^2*(s+∑ i,x i)) := by
    rw [sectionPair,← integral_const_mul,← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    by_cases hs : s ∈ Icc (0:ℝ) (2*L)
    · unfold R
      rw [indicator_of_mem hs,trial_eq hs hx,weight]
      have h : exp (-rad (s,x)/2)^2 = exp (-(∑ i,x i)) * exp (-s) := by
        rw [sq,← exp_add,← exp_add]
        congr 1
        unfold rad
        ring
      unfold rad at h ⊢
      linear_combination ((s+∑ i,x i)*product a x^2*slack s^2) * h
    rw [indicator_of_notMem hs,trial,indicator_of_notMem
      (show (s,x) ∉ full n L from fun h => hs h.1),zero_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_left (cost_bound hL (Finset.sum_nonneg fun i _ => hx.1 i))
    (weight_nonneg _ _)

lemma section_off (a : Vec n) (hx : x ∉ box n L) (g : State n) :
    sectionPair (trial a L) g x = 0 := by
  have h (s : ℝ) : trial a L (s,x) = 0 := indicator_of_notMem
    (show (s,x) ∉ full n L from fun h => hx h.2) _
  simp [sectionPair,h]

lemma box_bound {u a : Vec (n+1)} {T : ℝ} (hu : ∀ i,0 ≤ u i) (ha : ∀ i,0 < a i)
    (hs : ∑ i,a i = budget) (hL : 0 < L) (ht : 0 ≤ T)
    (hb : ∀ i,T ≤ u i*(retained L*score (a i) L)) : T ≤ M_var u := by
  apply bound_by_sections (trial_good ha hL.le) u (radius_pos ha hL)
  intro y
  by_cases hx : y ∈ box (n+1) L
  · have he : budget+∑ i,y i = ∑ i,(a i+y i) := by rw [Finset.sum_add_distrib,hs]
    refine (mul_le_mul_of_nonneg_left (radius_cost a hL.le hx) ht).trans ?_
    rw [he,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (hb i)
      (mul_nonneg (weight_nonneg a y) (add_nonneg (ha i).le (hx.1 i)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (section_lower ha hx i) (hu i))
    linarith only [h]
  simp only [section_off a hx,mul_zero,Finset.sum_const_zero,le_refl]

theorem weighted_lower {u a : Vec (n+1)} {T : ℝ} (hu : ∀ i,0 ≤ u i) (ha : ∀ i,0 < a i)
    (hs : ∑ i,a i = budget) (ht : ∀ i,T ≤ u i*gain (a i)) : T ≤ M_var u := by
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := exists_between h
  have hh : ∀ᶠ L : ℝ in atTop,∀ i,v < u i*(retained L*score (a i) L) := by
    rw [eventually_all]
    intro i
    have hl := retained_limit.mul (score_limit (ha i))
    rw [one_mul] at hl
    exact (hl.const_mul (u i)).eventually (Ioi_mem_nhds (hv'.trans_le (ht i)))
  obtain ⟨L,hL,hl⟩ := ((eventually_gt_atTop 0).and hh).exists
  exact hv.not_ge (box_bound hu ha hs hL ((M_var_nonneg u).trans hv.le) (fun i => (hl i).le))

theorem unweighted_lower (k : ℕ) :
    gain (budget / ((k+1:ℕ):ℝ)) ≤ M_var (fun _ : Fin (k+1) => 1) := by
  have hm : 0 < budget := by unfold budget; norm_num
  refine weighted_lower (a:=fun _ => budget / ((k+1:ℕ):ℝ)) (fun _ => zero_le_one)
    (fun _ => by positivity) ?_ (fun _ => le_of_eq (one_mul _).symm)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end TiltScore

section TiltLimit


/-! Passing to the constant selected by the original project. -/

def regular (x : ℝ) : ℝ :=
    (1-slope*x)^2 * (-eulerMascheroniConstant) + 2*slope + slope^2*(1-x) +
    (2*slope-slope^2*x)*(log x*x)

lemma regular_le {x : ℝ} (hx : 0 < x) : regular x ≤ gain x + log x := by
  have h := mul_le_mul_of_nonneg_left (radiusE_ge_neg_gamma_sub_log hx)
    (sq_nonneg (1-slope*x))
  unfold regular gain
  linarith only [h]

lemma regular_limit :
    Tendsto regular (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant + 2*slope + slope^2)) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun x : ℝ => log x*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have r := ((((h.const_mul slope).const_sub 1).pow 2).mul_const
    (-eulerMascheroniConstant)).add_const (2*slope)
  have t := ((r.add ((h.const_sub 1).const_mul (slope^2))).add
    (((h.const_mul (slope^2)).const_sub (2*slope)).mul hlog))
  unfold regular
  simpa only [mul_zero, sub_zero, one_pow, one_mul, mul_one, add_zero] using t

theorem constant_lower :
    -eulerMascheroniConstant + 2*slope + slope^2 - log budget ≤ sieveConstant := by
  have hm : 0 < budget := by unfold budget; norm_num
  have hv : Tendsto (fun k : ℕ => budget / ((k+1 : ℕ):ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k =>
      (show 0 < budget / ((k+1 : ℕ):ℝ) by positivity)⟩
    push_cast
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have ht := (tendsto_add_atTop_iff_nat 1).mpr sieveConstant_spec.2.1
  refine le_of_tendsto_of_tendsto' ((regular_limit.comp hv).sub_const (log budget)) ht ?_
  intro k
  change regular (budget/((k+1:ℕ):ℝ)) - log budget ≤
    M_var (fun _ : Fin (k+1) => 1) - log ((k+1:ℕ):ℝ)
  have h := regular_le (show 0 < budget / ((k+1 : ℕ):ℝ) by positivity)
  rw [log_div hm.ne' (by positivity)] at h
  linarith only [h,unweighted_lower k]

/-! A short upper estimate for Euler's constant via a corrected harmonic sum. -/
private def remainder (n : ℕ) : ℝ := (harmonic n : ℝ) - log n - 1/(2*(n:ℝ)+1)

private lemma remainder_step {n : ℕ} (hn : 0 < n) :
    remainder (n+1) ≤ remainder n := by
  have h : 0 < (n:ℝ) := by positivity
  have hx : 1/(2*(n:ℝ)+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha := Real.sum_range_le_log_div (by positivity) hx 1
  rw [show (1+1/(2*(n:ℝ)+1))/(1-1/(2*(n:ℝ)+1)) = ((n:ℝ)+1)/n by
    have ht : 1-1/(2*(n:ℝ)+1) ≠ 0 := by linarith
    field_simp
    ring, Real.log_div (by positivity) h.ne'] at ha
  norm_num at ha
  have hb : 1/((n:ℝ)+1) + 1/(2*n+1:ℝ) - 1/(2*(n+1)+1:ℝ) ≤ 2/(2*n+1:ℝ) := by
    field_simp
    linarith
  unfold remainder
  rw [harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv, one_mul] at hb ha ⊢
  linarith only [ha,hb]

private lemma gamma_le_rem {m : ℕ} (hm : 0 < m) :
    eulerMascheroniConstant ≤ remainder m := by
  have ht : Tendsto (fun n : ℕ => 1/(2*(n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have hh : Tendsto remainder atTop (𝓝 eulerMascheroniConstant) := by
    unfold remainder
    simpa only [sub_zero] using (Real.tendsto_harmonic_sub_log.sub ht)
  refine le_of_tendsto hh ?_
  filter_upwards [eventually_ge_atTop m] with n h
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact (remainder_step (hm.trans_le h)).trans ih

private def harmonicUpper : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicUpper n + (1000000000000 / (n+1) + 1)

private lemma harmonicUpper_bound (n : ℕ) :
    1000000000000 * (harmonic n:ℝ) ≤ (harmonicUpper n:ℝ) := by
  induction n with
  | zero => simp [harmonicUpper]
  | succ n ih =>
    have h : (1000000000000:ℕ) < (1000000000000/(n+1)+1)*(n+1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    have h' : (1000000000000:ℝ) < (((1000000000000/(n+1):ℕ):ℝ)+1)*(n+1) := by
      exact_mod_cast h
    rw [← div_lt_iff₀ (by positivity), div_eq_mul_inv] at h'
    rw [harmonicUpper, harmonic_succ]
    push_cast
    linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private lemma sum_1024 : harmonicUpper 1024 = 7509175672864 := by decide +kernel

theorem gamma_upper : eulerMascheroniConstant < 577216/1000000 := by
  have h := harmonicUpper_bound 1024
  rw [sum_1024] at h
  have a := gamma_le_rem (by decide : 0 < 1024)
  unfold remainder at a
  have hl : log 1024 = 10 * log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
  generalize harmonic 1024 = H at h a
  norm_num at h a
  linarith [Real.log_two_gt_d9]

lemma log_budget : log budget < 9637931/10000000 := by
  rw [Real.log_lt_iff_lt_exp (by unfold budget; norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
  unfold budget
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem constant_numeric : -(37136/100000:ℝ) < sieveConstant := by
  refine lt_of_lt_of_le ?_ constant_lower
  unfold slope
  linarith only [gamma_upper,log_budget]

theorem all_dimensions {n : ℕ} (hn : 0 < n) :
    log n - 37136/100000 < Mk_val n := by
  refine lt_of_lt_of_le ?_ (sieveConstant_spec.2.2 n hn)
  linarith only [constant_numeric]

end TiltLimit

end
end XorOpenProblems.Tilt

