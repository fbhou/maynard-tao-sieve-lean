module

public import MaynardTaoAnalytic.WeightedFock
public import MaynardTaoAnalytic.RadiusStrip

@[expose] public section

namespace MaynardTaoAnalytic.Radial
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Product trials on an explicit compact box. The slack coordinate
has twice the length of each ordinary coordinate. -/
open Set
variable {n : ℕ} {a : Vec n} {L : ℝ} {x : Vec n}

def box (n : ℕ) (L : ℝ) := Icc (0:Vec n) (fun _ => L)
def full (n : ℕ) (L : ℝ) := Icc (0:ℝ) (2*L) ×ˢ box n L
def prodInv (a x : Vec n) := ∏ i,(a i+x i)⁻¹
def trial (a : Vec n) (L : ℝ) : State n :=
  (full n L).indicator (fun z => exp (-rad z/2)*prodInv a z.2)

lemma prod_pos (ha : ∀ i,0 < a i) (hx : x ∈ box n L) :
    0 < prodInv a x :=
  Finset.prod_pos fun i _ => inv_pos.mpr (add_pos_of_pos_of_nonneg (ha i) (hx.1 i))

lemma trial_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) (2*L)) (hx : x ∈ box n L) :
    trial a L (s,x) = exp (-rad (s,x)/2)*prodInv a x :=
  indicator_of_mem (show (s,x) ∈ full n L from ⟨hs,hx⟩) _

lemma trial_pos (ha : ∀ i,0 < a i) (L : ℝ) (z : Space n) :
    0 ≤ trial a L z := by
  unfold trial;by_cases h : z ∈ full n L
  · rw [indicator_of_mem h];exact mul_nonneg (exp_pos _).le (prod_pos ha h.2).le
  rw [indicator_of_notMem h]

lemma trial_good (ha : ∀ i,0 < a i) (L : ℝ) :
    Good ((n+2:ℝ)*L) (trial a L) := by
  have hu (z : Space n) (h : trial a L z ≠ 0) : z ∈ full n L := by
    by_contra hz;exact h (indicator_of_notMem hz _)
  refine ⟨?_,⟨∏ i,(a i)⁻¹,Finset.prod_nonneg fun i _ => (inv_pos.mpr (ha i)).le,?_⟩,?_⟩
  · unfold trial
    apply Measurable.indicator _ (measurableSet_Icc.prod measurableSet_Icc)
    unfold prodInv rad;fun_prop
  · intro z
    by_cases h : z ∈ full n L
    · rw [abs_of_nonneg (trial_pos ha _ _),trial,indicator_of_mem h]
      have hr : 0 ≤ rad z := add_nonneg h.1.1 (Finset.sum_nonneg fun i _ => h.2.1 i)
      refine (mul_le_of_le_one_left (prod_pos ha h.2).le (exp_le_one_iff.mpr (by linarith))).trans ?_
      exact finset_prod_le_prod_nonneg Finset.univ
        (fun i _ => (inv_pos.mpr (add_pos_of_pos_of_nonneg (ha i) (h.2.1 i))).le)
        (fun i _ => inv_anti₀ (ha i) (le_add_of_nonneg_right (h.2.1 i)))
    rw [trial,indicator_of_notMem h,abs_zero]
    exact Finset.prod_nonneg fun i _ => (inv_pos.mpr (ha i)).le
  · intro z h
    obtain ⟨hs,hx⟩ := hu z h
    refine ⟨hs.1,hx.1,?_⟩
    have hb : ∑ i,z.2 i ≤ ∑ _i : Fin n,L := Finset.sum_le_sum fun i _ => hx.2 i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    unfold rad;linarith [hs.2]

lemma radius_pos (ha : ∀ i,0 < a i) (hL : 0 < L) :
    0 < pair (trial a L) (R (trial a L)) := by
  let f := trial a L
  have hf := trial_good ha L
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
      unfold f;rw [trial_eq hs' hy];exact mul_pos (exp_pos _) (prod_pos ha hy)
    exact (mul_pos hv (mul_pos hr hv)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hu)
  have he : box n L = Set.pi Set.univ (fun _ : Fin n => Icc (0:ℝ) L) := by
    ext y;simp [box,Pi.le_def]
  rw [Measure.volume_eq_prod,Measure.prod_prod,he,volume_pi_pi,Real.volume_Ioc]
  simp only [Real.volume_Icc,sub_zero]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hL).ne'
    (Finset.prod_ne_zero_iff.mpr fun _ _ => (ENNReal.ofReal_pos.mpr hL).ne')

end
end MaynardTaoAnalytic.Radial

