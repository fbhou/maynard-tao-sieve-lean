module

public import MaynardTaoAnalytic.BranchLocalization

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A Lipschitz test on the empirical mean of any band. -/
open Moments Finset
variable {n : ℕ} {g : ℝ → ℝ} {N T α b lam : ℝ}

def ramp (b α : ℝ) (g : ℝ → ℝ) (x : Vec n) :=
  max (avg b g x - (mean g+8*α)) 0

lemma Band.mean_int (hg : Band g) : IntegrableOn g (Set.Icc (0:ℝ) 1) := by
  refine (integrableOn_const (C:=(1:ℝ)) isCompact_Icc.measure_lt_top.ne).mono'
    hg.meas.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (hg.range _).1];exact (hg.range _).2

lemma Band.mean_le (hg : Band g) : mean g ≤ 1 := by
  refine (setIntegral_mono_on hg.mean_int
    (integrableOn_const (C:=(1:ℝ)) isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (fun t _ => (hg.range t).2)).trans_eq ?_
  norm_num [setIntegral_const,Measure.real,Real.volume_Icc]

lemma Band.ramp_test (hg : Band g) (ha : 0 ≤ α) (b : ℝ) (n : ℕ) :
    Test (ramp (n:=n) b α g) := by
  have h := hg.avg_test b n
  refine ⟨(h.meas.sub_const _).max measurable_const,fun x hx => ⟨le_max_right _ _,?_⟩⟩
  exact max_le (by linarith [(h.range x hx).2,hg.mean_pos]) zero_le_one

lemma Band.ramp_fix (hg : Band g) (ha : 0 ≤ α) (b : ℝ) (i : Fin (n+1)) :
    ∃ k,Test k ∧ Fixed i k ∧ ∀ x ∈ simplex (n+1),
      (ramp b α g x-k x)^2 ≤ (1/(↑(n+1:ℕ):ℝ))^2 := by
  let z := fun x : Vec (n+1) => Function.update x i 0
  have hz (x : Vec (n+1)) (h : x ∈ simplex (n+1)) : z x ∈ simplex (n+1) := by
    constructor
    · intro j;by_cases hj : j = i
      · simp [z,hj]
      simp only [z,Function.update_of_ne hj];exact h.1 _
    refine le_trans (sum_le_sum (g:=x) ?_) h.2
    intro j _
    by_cases hj : j = i
    · simp [z,hj,h.1 i]
    simp [z,hj]
  have hm : Measurable z := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · simp [hj,z]
    simp only [z,Function.update_of_ne hj];fun_prop
  have ht := hg.ramp_test ha b (n+1)
  refine ⟨ramp b α g ∘ z,⟨ht.meas.comp hm,fun x h => ht.range _ (hz x h)⟩,
    fun x t => by simp [z],fun x hx => ?_⟩
  have he : ∑ j ∈ univ.erase i,sample b j g (z x) = ∑ j ∈ univ.erase i,sample b j g x := by
    exact sum_congr rfl fun j hj => by
      simp only [sample,z,Function.update_of_ne (mem_erase.mp hj).1]
  have hs : |avg b g x - avg b g (z x)| ≤ 1/(↑(n+1:ℕ):ℝ) := by
    unfold avg
    rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < (↑(n+1:ℕ):ℝ)),
      ← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => sample b j g (z x))
        (mem_univ i),he,add_sub_add_right_eq_sub]
    apply div_le_div_of_nonneg_right _ (by positivity)
    obtain ⟨h₁,h₂⟩ := (hg.sample_test b i).range x hx
    obtain ⟨h₃,h₄⟩ := (hg.sample_test b i).range _ (hz x hx)
    rw [abs_le];constructor <;>linarith
  have hl : |ramp b α g x - ramp b α g (z x)| ≤ 1/(↑(n+1:ℕ):ℝ) := by
    rw [abs_le] at hs ⊢
    unfold ramp
    have hp : 0 ≤ 1/(↑(n+1:ℕ):ℝ) := by positivity
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  rw [Function.comp_apply,← sq_abs (ramp b α g x-_)]
  exact pow_le_pow_left₀ (abs_nonneg _) hl _

lemma Band.ramp_floor (hg : Band g) (ha : 0 ≤ α) (b : ℝ) (f : L2Simplex n) :
    (mean g+8*α)*‖(hg.ramp_test ha b n).act f‖^2 ≤
      E ((hg.ramp_test ha b n).act f) (avg b g) := by
  let h := hg.ramp_test ha b n
  let q := h.act f
  change (mean g+8*α)*‖q‖^2 ≤ E q (avg b g)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,E,← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner _ _).const_mul _) ((hg.avg_test b n).ev_int _) ?_
  filter_upwards [h.ae f] with x hx
  rw [Real.inner_apply,← sq]
  rcases le_total (mean g+8*α) (avg b g x) with h₁|h₁
  · exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  have hz : q x = 0 := hx.trans (by rw [ramp,max_eq_right (sub_nonpos.mpr h₁),zero_mul])
  simp [hz]

end
end MaynardTaoAnalytic.Gap

