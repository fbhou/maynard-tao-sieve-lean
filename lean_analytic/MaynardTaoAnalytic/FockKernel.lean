module

public import MaynardTaoAnalytic.FockDomain

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Fiber integration preserving the total radius. -/
open Set
variable {n : ℕ} {f g : State n} {b : ℝ}

def move (i : Fin n) (p : Space n) (t : ℝ) : Space n :=
  (p.1+p.2 i-t,Function.update p.2 i t)

def K (i : Fin n) (f : State n) : State n := fun p =>
  if 0 ≤ p.1 ∧ 0 ≤ p.2 i then ∫ t, f (move i p t) else 0

lemma rad_move (i : Fin n) (p : Space n) (t : ℝ) : rad (move i p t) = rad p := by
  unfold rad move
  simp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ p.2 (Finset.mem_univ i),Function.update_self]
  have he : ∑ j ∈ Finset.univ.erase i, Function.update p.2 i t j =
      ∑ j ∈ Finset.univ.erase i, p.2 j := Finset.sum_congr rfl fun j hj =>
        Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [he];ring

lemma K_nonneg (i : Fin n) (hf : ∀ p, 0 ≤ f p) (p : Space n) : 0 ≤ K i f p := by
  unfold K;split
  · exact integral_nonneg fun _ => hf _
  · exact le_rfl

lemma Good.K (hf : Good b f) (i : Fin n) : Good b (Fock.K i f) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  constructor
  · have hm : Measurable (fun z : Space n × ℝ => f (move i z.1 z.2)) := by
      apply hf.meas.comp
      unfold move
      refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun j => ?_)
      by_cases hj : j = i
      · subst j; simp only [Function.update_self];fun_prop
      · simp only [Function.update_of_ne hj];fun_prop
    exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)))
      hm.stronglyMeasurable.integral_prod_right'.measurable measurable_const
  · refine ⟨B*(volume.real (Icc (0:ℝ) b)),by positivity,fun p => ?_⟩
    unfold Fock.K;split
    · have he : (∫ t, f (move i p t)) = ∫ t in Icc (0:ℝ) b, f (move i p t) := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1;ext t
        by_cases ht : t ∈ Icc (0:ℝ) b
        · rw [indicator_of_mem ht]
        rw [indicator_of_notMem ht]
        by_contra hne
        have hr := hf.supp _ hne
        have hmem : (move i p t).2 i ∈ Icc (0:ℝ) b :=
          ⟨hr.2.1 _,(hr.bounds _).1.trans hr.2.2⟩
        simp [move] at hmem
        exact ht hmem
      rw [he,← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const (by simp)
        (fun t _ => by rw [Real.norm_eq_abs]; exact h _)
    · rw [abs_zero];positivity
  · intro p hp
    unfold Fock.K at hp
    split_ifs at hp with he
    · by_contra hbad
      apply hp
      have hh (t) : f (move i p t) = 0 := by
        by_contra hne
        have hr := hf.supp _ hne
        apply hbad
        refine ⟨he.1,fun j => ?_,(rad_move i p t) ▸ hr.2.2⟩
        by_cases hj : j = i
        · exact hj.symm ▸ he.2
        simpa only [move, Function.update_of_ne hj] using hr.2.1 j
      simp_rw [hh,integral_zero]
    · exact (hp rfl).elim

def H (f : State n) : State n := fun p => ∑ i,K i f p

lemma Good.H (hf : Good b f) : Good b (Fock.H f) := Good.sum _ hf.K

lemma pair_H (hf : Good b f) (hg : Good b g) :
    pair f (H g) = ∑ i,pair f (K i g) := by
  unfold H
  rw [swap_pair,pair_sum hf Finset.univ hg.K]
  exact Finset.sum_congr rfl fun i _ => swap_pair _ _

end
end MaynardTaoAnalytic.Fock
