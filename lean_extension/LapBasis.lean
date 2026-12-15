module

public import LapBuckets

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A fixed-radius trial with polynomial dependence on the slack
and on the sum of squared coordinates. -/
abbrev Key := ℕ × ℕ

variable {n : ℕ} {a z s R : ℝ}
open Finset hiding Ioi Ici Icc

def positivePower (k : ℕ) (x : ℝ) := (Ioi (0:ℝ)).indicator (fun t => t^k) x

def base (a : ℝ) (X : Vec n) := (∏ i,cell a (X i))/√(n.factorial:ℝ)

def mono (a : ℝ) (i : Key) (R : ℝ) (X : Vec n) :=
  base a X * positivePower i.1 (R-feature 1 X) * feature 2 X^i.2

@[fun_prop] lemma power_meas (k : ℕ) : Measurable (positivePower k) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

@[fun_prop] lemma feature_cont (n r : ℕ) : Continuous (feature (n:=n) r) := by
  unfold feature;fun_prop

@[fun_prop] lemma base_meas (n : ℕ) (a : ℝ) : Measurable (base (n:=n) a) := by
  unfold base;fun_prop

@[fun_prop] lemma mono_meas {α : Type} [MeasurableSpace α] {r : α → ℝ} {X : α → Vec n}
    (a : ℝ) (i : Key) (hr : Measurable r) (hx : Measurable X) :
    Measurable (fun t => mono a i (r t) (X t)) := by
  unfold mono;fun_prop

lemma power_at (hs : 0 < s) (k : ℕ) : positivePower k s = s^k :=
  indicator_of_mem (show s ∈ Ioi 0 from hs) _

lemma power_off (hs : s ≤ 0) (k : ℕ) : positivePower k s = 0 :=
  indicator_of_notMem (show s ∉ Ioi 0 from not_lt.mpr hs) _

lemma power_mul (i j : ℕ) (s : ℝ) :
    positivePower i s * positivePower j s = positivePower (i+j) s := by
  rcases lt_or_ge 0 s with h|h
  · simp only [power_at h,pow_add]
  simp [power_off h]

lemma power_eval (hz : 0 < z) (k : ℕ) :
    Evaluates (fun s => fall z s * positivePower k s) (moment z k) := by
  have h := (moment_int hz k).integrable_indicator measurableSet_Ioi
  refine ((Evaluates.refl h).congr ?_ ?_)
  · intro x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hx),power_at hx]
    rw [indicator_of_notMem (show x ∉ Ioi 0 from hx),power_off (le_of_not_gt hx),mul_zero]
  rw [integral_indicator measurableSet_Ioi,moment_eq hz]

lemma base_good {X : Vec n} (hx : base a X ≠ 0) (i : Fin n) : a < X i := by
  by_contra h
  have he : ∏ r,cell a (X r) = 0 := prod_eq_zero (mem_univ i) (cell_off (le_of_not_gt h))
  exact hx (by rw [base,he,zero_div])

lemma mono_good {X : Vec n} {i : Key} (ha : 0 < a) (hx : mono a i R X ≠ 0) :
    X ∈ scaledSimplex n R ∧ X ∈ Ladder.hard n a ∧ 0 < R := by
  have hb := base_good (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have ht : 0 < R-feature 1 X := lt_of_not_ge (fun h =>
    hx (by rw [mono,power_off h,mul_zero,zero_mul]))
  simp only [feature,pow_one] at ht
  have h₁ : ∀ j,0 ≤ X j := fun j => ha.le.trans (hb j).le
  exact ⟨⟨h₁,(sub_pos.mp ht).le⟩,fun j => (hb j).le,
    lt_of_le_of_lt (sum_nonneg fun j _ => h₁ j) (sub_pos.mp ht)⟩

lemma mono_sym (a : ℝ) (i : Key) (R : ℝ) : Sym (mono (n:=n) a i R) := by
  intro X σ
  have he (r) : feature r (X ∘ σ) = feature r X := Equiv.sum_comp σ (fun j => X j ^ r)
  have hv : base a (X ∘ σ) = base a X := by
    rw [base,base,←Equiv.prod_comp σ (fun j => cell a (X j))]
    rfl
  rw [mono,mono,he,he,hv]

lemma mono_fit (ha : 0 < a) (i : Key) (n : ℕ) (R : ℝ) :
    Fit R (mono (n:=n) a i R) := by
  have hc : Continuous (fun X : Vec n => (R-feature 1 X)^i.1*feature 2 X^i.2) := by fun_prop
  have hs : IsCompact (scaledSimplex n R) := by
    have hsub : scaledSimplex n R ⊆ Set.pi Set.univ (fun _ => Icc (0:ℝ) R) := by
      intro X hx r _
      exact ⟨hx.1 r,(single_le_sum (f:=X) (fun j _ => hx.1 j) (mem_univ r)).trans hx.2⟩
    have hclosed : IsClosed (scaledSimplex n R) := by
      have he : scaledSimplex n R = Ici 0 ∩ {X : Vec n | (∑ i,X i) ≤ R} := rfl
      rw [he]
      exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)
    exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨mono_meas _ _ measurable_const measurable_id,
    (a⁻¹^n/√(n.factorial:ℝ))*|C|,by positivity,?_⟩,
    fun _ hx => (mono_good ha hx).1⟩
  intro X
  by_cases hx : mono a i R X = 0
  · rw [hx,abs_zero];positivity
  have hb := base_good (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have ht : 0 < R-feature 1 X := lt_of_not_ge (fun h =>
    hx (by rw [mono,power_off h,mul_zero,zero_mul]))
  have hw : |base a X| ≤ a⁻¹^n/√(n.factorial:ℝ) := by
    rw [base,abs_div,abs_of_nonneg (sqrt_nonneg _),Finset.abs_prod]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have hj (j : Fin n) : |cell a (X j)| ≤ a⁻¹ := by
      rw [cell_at (hb j),abs_of_pos (inv_pos.mpr (ha.trans (hb j)))]
      exact inv_anti₀ ha (hb j).le
    simpa using finset_prod_le_prod_nonneg univ (fun j _ => abs_nonneg (cell a (X j))) (fun j _ => hj j)
  rw [mono,power_at ht,mul_assoc,abs_mul]
  exact mul_le_mul hw ((hC X (mono_good ha hx).1).trans (le_abs_self _)) (abs_nonneg _)
    (by positivity)

end
end XorOpenProblems.Laplace
