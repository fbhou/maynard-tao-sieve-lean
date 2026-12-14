module

public import MaynardTaoAnalytic.ShortFiberDual

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded functions of the slack and the coordinates, supported
on the positive cone of radius at most b. The slack is a free variable. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Space (n : ℕ) := ℝ × Vec n
abbrev State (n : ℕ) := Space n → ℝ

variable {n : ℕ} {b : ℝ} {f g : State n}
def rad (p : Space n) := p.1 + ∑ i, p.2 i
def region (b : ℝ) (p : Space n) := 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ rad p ≤ b

lemma region.sum {p : Space n} (h : region b p) : 0 ≤ ∑ j, p.2 j :=
  Finset.sum_nonneg fun i _ => h.2.1 i

lemma region.bounds {p : Space n} (h : region b p) (i : Fin n) :
    p.2 i ≤ rad p ∧ 0 ≤ rad p := by
  have he := Finset.single_le_sum (s := Finset.univ) (f := p.2) (fun j _ => h.2.1 j)
    (Finset.mem_univ i)
  exact ⟨he.trans (le_add_of_nonneg_left h.1),add_nonneg h.1 h.sum⟩

structure Good (b : ℝ) (f : State n) : Prop where
  meas : Measurable f
  bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |f p| ≤ B
  supp : ∀ p, f p ≠ 0 → region b p

lemma Good.mono {c : ℝ} (hf : Good b f) (hbc : b ≤ c) : Good c f :=
  ⟨hf.meas,hf.bdd,fun p hp => by
    obtain ⟨h₁,h₂,h₃⟩ := hf.supp p hp
    exact ⟨h₁,h₂,h₃.trans hbc⟩⟩

lemma Good.int (hf : Good b f) : Integrable f volume := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  let V := Set.Icc (0:ℝ) b ×ˢ Set.Icc (0 : Vec n) (fun _ => b)
  have hc : IsCompact V := isCompact_Icc.prod isCompact_Icc
  refine ((integrableOn_const (C := B) hc.measure_lt_top.ne).integrable_indicator
    hc.measurableSet).mono' hf.meas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ V
  · rw [Set.indicator_of_mem hp,Real.norm_eq_abs]; exact h p
  · rw [Set.indicator_of_notMem hp]
    have hzero : f p = 0 := by
      by_contra he
      have hr := hf.supp p he
      apply hp
      exact ⟨⟨hr.1,(le_add_of_nonneg_right hr.sum).trans hr.2.2⟩,hr.2.1,
        fun i => (hr.bounds i).1.trans hr.2.2⟩
    simp [hzero]

lemma Good.mul (hf : Good b f) (hg : Good b g) : Good b (fun p => f p*g p) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  obtain ⟨C,hC,h'⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas,⟨B*C,mul_nonneg hB hC,fun p => ?_⟩,fun p hp =>
    hf.supp p (left_ne_zero_of_mul hp)⟩
  rw [abs_mul];exact mul_le_mul (h p) (h' p) (abs_nonneg _) hB

lemma Good.sum {ι : Type} (I : Finset ι) {F : ι → State n} (h : ∀ i, Good b (F i)) :
    Good b (fun p => ∑ i ∈ I, F i p) := by
  choose B hB hb using fun i => (h i).bdd
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (h i).meas),⟨∑ i ∈ I, B i,
    Finset.sum_nonneg fun i _ => hB i,fun p => ?_⟩,fun p hp => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i p)
  · obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact (h i).supp p hi

def R (f : State n) : State n := fun p => rad p * f p
def X (i : Fin n) (f : State n) : State n := fun p => p.2 i * f p

lemma Good.R (hf : Good b f) : Good b (Fock.R f) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  refine ⟨(show Measurable (@rad n) by unfold rad;fun_prop).mul hf.meas,
    ⟨|b| * B,by positivity,fun p => ?_⟩,fun p hp => hf.supp p (right_ne_zero_of_mul hp)⟩
  by_cases hp : f p = 0
  · simp only [Fock.R,hp,mul_zero,abs_zero];positivity
  have hr := hf.supp p hp
  have hr0 : 0 ≤ rad p := add_nonneg hr.1 hr.sum
  rw [Fock.R,abs_mul,abs_of_nonneg hr0]
  exact mul_le_mul (hr.2.2.trans (le_abs_self _)) (h p) (abs_nonneg _) (abs_nonneg _)

lemma Good.X (hf : Good b f) (i : Fin n) : Good b (Fock.X i f) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  refine ⟨(show Measurable (fun p : Space n => p.2 i) by fun_prop).mul hf.meas,
    ⟨|b| * B,by positivity,fun p => ?_⟩,fun p hp => hf.supp p (right_ne_zero_of_mul hp)⟩
  by_cases hp : f p = 0
  · simp only [Fock.X,hp,mul_zero,abs_zero];positivity
  have hr := hf.supp p hp
  rw [Fock.X,abs_mul,abs_of_nonneg (hr.2.1 i)]
  exact mul_le_mul (((hr.bounds i).1.trans hr.2.2).trans (le_abs_self _)) (h p)
    (abs_nonneg _) (abs_nonneg _)

def pair (f g : State n) := ∫ p, f p*g p

lemma swap_pair (f g : State n) : pair f g = pair g f := by
  unfold pair;congr 1;ext;ring

lemma pair_sum (hg : Good b g) {ι : Type} (I : Finset ι) {F : ι → State n}
    (h : ∀ i, Good b (F i)) : pair (fun p => ∑ i ∈ I,F i p) g = ∑ i ∈ I,pair (F i) g := by
  unfold pair
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum I fun i _ => ((h i).mul hg).int

lemma pair_R (f g : State n) : pair f (R g) = pair (R f) g := by
  unfold pair R;congr 1;ext;ring

lemma pair_X (i : Fin n) (f g : State n) : pair f (X i g) = pair (X i f) g := by
  unfold pair X;congr 1;ext;ring

end
end MaynardTaoAnalytic.Fock
