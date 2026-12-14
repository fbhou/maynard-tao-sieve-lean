module

public import MaynardTaoAnalytic.MiddleGain
public import MaynardTaoAnalytic.OuterGain
public import MaynardTaoAnalytic.ShiftPenalty

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Three intervals of the new coordinate. The short and middle
coefficients multiply the old marginal. The outer term is retained
throughout the middle interval as well. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D K d r s y : ℝ} {F : Vec (n+1) → ℝ}

def innerFn (T D d y : ℝ) := w T d y - 2/D
def midFn (m D E y : ℝ) := kernel m D y/m - 2*(1/(m*y))*E
def outFn (m D B d : ℝ) (F : Vec (n+1) → ℝ) (y : ℝ) :=
  outer B F (shape m D) y - d*budget m D F y

def assemble (r s : ℝ) (f g h : ℝ → ℝ) (y : ℝ) :=
  (Ico (0:ℝ) r).indicator f y + (Icc r 1).indicator g y + (Icc r s).indicator h y

def pick (T d m r s : ℝ) (y : ℝ) :=
  (Ico (0:ℝ) r).indicator (shape T d) y +
  (Icc r s).indicator (fun t => 1/(m*t)) y

def profileChoice (m D r : ℝ) (y t : ℝ) :=
  (Icc r 1).indicator (fun _ => shape m D t) y

lemma pick_fn (ht : 0 < T) (hd : 0 < d) (hm : 0 < m) (hr : 0 < r) (s : ℝ) :
    BFn (pick T d m r s) := by
  apply ((shape_fn ht hd).cut measurableSet_Ico).add
  have hc := rec_cont (s:=s) hm hr
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨Measurable.indicator (by fun_prop) measurableSet_Icc,|C|,abs_nonneg _,fun t => ?_⟩
  by_cases h : t ∈ Icc r s
  · rw [indicator_of_mem h];exact (hC t h).trans (le_abs_self _)
  simp [h]

lemma profileChoice_fn (hm : 0 < m) (hd : 0 < D) (r : ℝ) :
    BFn (fun p : ℝ × ℝ => profileChoice m D r p.1 p.2) :=
  ((shape_fn hm hd).comp measurable_snd).cut
    (show MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc r 1} from measurable_fst measurableSet_Icc)

lemma Model.assembled_gain (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 < B) (hm : m = M_var_any a) (hd : D = T-m)
    (hm0 : 0 < m) (hd0 : 0 < D) (hd' : 0 < d) (hk : 1 ≤ K)
    (hl : r = lo m D K) (hu : s = hi m D K) (hy : y ∈ Icc (0:ℝ) 1) :
    assemble r s (innerFn T D d) (outFn m D B d F)
      (midFn m D (midLoss K (excess T D (J B F)) (J B F/m^2))) y ≤
        gain B d F y (pick T d m r s y) (profileChoice m D r y) := by
  have hk0 : 0 < K := by linarith
  have hr : 0 < r := hl.symm ▸ lo_pos hm0 hd0 hk0
  unfold assemble pick
  by_cases h : y < r
  · have he : profileChoice m D r y = fun _ => 0 := by
      ext t;exact indicator_of_notMem (show y ∉ Icc r 1 from fun z => h.not_ge z.1) _
    have h₁ := show y ∈ Ico 0 r from ⟨hy.1,h⟩
    have h₂ := show y ∉ Icc r 1 from fun z => h.not_ge z.1
    have h₃ := show y ∉ Icc r s from fun z => h.not_ge z.1
    rw [indicator_of_mem h₁,indicator_of_notMem h₂,indicator_of_notMem h₃,
      indicator_of_mem h₁,indicator_of_notMem h₃,add_zero,add_zero,add_zero,he,shape_eq hy]
    exact hf.short_gain ht hb.le hm hd hm0 hd0 hd' hy.1
  have h₁ := show y ∉ Ico 0 r from fun z => h z.2
  have h₂ := show y ∈ Icc r 1 from ⟨le_of_not_gt h,hy.2⟩
  have hy0 := hr.trans_le h₂.1
  have he : profileChoice m D r y = shape m D := by ext t;exact indicator_of_mem h₂ _
  rw [indicator_of_notMem h₁,indicator_of_mem h₂,indicator_of_notMem h₁,zero_add,zero_add,
    he,hf.toFit.gain_eq B d _ hy.1 (shape_fn hm0 hd0)]
  unfold outFn
  by_cases h₃ : y ∈ Icc r s
  · rw [indicator_of_mem h₃,indicator_of_mem h₃]
    have hm' := hf.middle_gain hm hd hm0 hd0 hk0.le hy0 (h₃.2.trans_eq hu)
    have hp : penalty F y (1/(m*y)) (shape m D) ≤ budget m D F y :=
      hf.penalty_le hy.1 (shape_fn hm0 hd0) _
    unfold midFn;linarith only [hm',mul_le_mul_of_nonneg_left hp hd'.le]
  rw [indicator_of_notMem h₃,indicator_of_notMem h₃]
  have hp : penalty F y 0 (shape m D) ≤ budget m D F y := by
    refine (hf.penalty_le hy.1 (shape_fn hm0 hd0) _).trans ?_
    unfold budget tailNorm
    exact add_le_add (by nlinarith [sq_nonneg (1/(m*y))]) le_rfl
  linarith only [mul_le_mul_of_nonneg_left hp hd'.le]

end
end MaynardTaoAnalytic.Relative

