module

public import MaynardTaoAnalytic.QuantileVariance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite-grid form of uniform convergence in probability. -/
open Set Topology
variable {n : ℕ} {q : ℝ}

lemma empirical_mono (x : Vec (n+2)) : Monotone (fun q => empirical q x) := by
  intro q r h
  unfold empirical
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩

lemma empirical_meas (n : ℕ) (q : ℝ) : Measurable (@empirical n q) := by
  have he : empirical (n:=n) q = fun x => (∑ i, centered (scale n) q (x i))/((n+2:ℕ):ℝ)+q :=
    funext fun x => (sub_eq_iff_eq_add).mp (empirical_center q x)
  rw [he]
  exact ((Finset.measurable_fun_sum _ fun i _ =>
    (centered_meas _ _).comp (measurable_pi_apply i)).div_const _).add_const _

lemma empirical_range (q : ℝ) (x : Vec (n+2)) :
    0 ≤ empirical q x ∧ empirical q x ≤ 1 := by
  unfold empirical
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

lemma variance_int (f : L2Simplex (n+2)) (hq : q ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => (onSimplex (n+2) f x)^2 * (empirical q x - q)^2) volume := by
  apply integrable_test (L2Simplex.integrable_sq_onSimplex f)
    (((empirical_meas n q).sub_const _).pow_const _)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  obtain ⟨h₁,h₂⟩ := empirical_range q x
  nlinarith [hq.1,hq.2]

lemma cdf_grid {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℝ, (∀ q ∈ S, q ∈ Icc (0:ℝ) 1) ∧
      ∀ q ∈ Icc (0:ℝ) 1, ∃ a ∈ S, ∃ b ∈ S, a ≤ q ∧ q ≤ b ∧ b-a < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm0 := (one_div_pos.mpr hε).trans hm
  let S := (Finset.range (m+1)).image (fun i : ℕ => (i:ℝ)/m)
  have hS (i : ℕ) (hi : i ≤ m) : (i:ℝ)/m ∈ S :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  refine ⟨S,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨by positivity,(div_le_one hm0).mpr (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
  intro q hq
  rcases hq.2.eq_or_lt with he|he
  · have h₁ : (1:ℝ) ∈ S := by simpa [div_self hm0.ne'] using hS m le_rfl
    exact ⟨1,h₁,1,h₁,he.ge,he.le,by linarith⟩
  let i := ⌊q*m⌋₊
  have h₀ : 0 ≤ q*m := mul_nonneg hq.1 hm0.le
  have hi : i < m := (Nat.floor_lt h₀).mpr (mul_lt_of_lt_one_left hm0 he)
  refine ⟨_,hS i hi.le,_,hS (i+1) hi, (div_le_iff₀ hm0).mpr (Nat.floor_le h₀),?_,?_⟩
  · rw [le_div_iff₀ hm0,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  · rw [← sub_div,Nat.cast_succ,add_sub_cancel_left,div_lt_iff₀ hm0]
    linarith [(div_lt_iff₀ hε).mp hm]

def gridError (S : Finset ℝ) (x : Vec (n+2)) := ∑ q ∈ S, (empirical q x - q)^2

theorem empirical_uniform_probability {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ f : L2Simplex (n+2), Maximizing f →
      ∃ B : Set (Vec (n+2)), MeasurableSet B ∧
        (∫ x in B, (onSimplex (n+2) f x)^2) < η ∧
        ∀ x ∉ B, ∀ q ∈ Icc (0:ℝ) 1, |empirical q x - q| < ε := by
  obtain ⟨S,hS,hgrid⟩ := cdf_grid (show 0 < ε/2 by positivity)
  let d := (ε/2)^2
  have hd : 0 < d := by unfold d; positivity
  let r := d*η/(S.card+1:ℝ)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [maximizing_empirical_variance hr] with n hn
  intro f hf
  let B := {x : Vec (n+2) | d ≤ gridError S x}
  have hm : MeasurableSet B := measurableSet_le measurable_const (Finset.measurable_fun_sum _
    (fun q _ => ((empirical_meas n q).sub_const _).pow_const _))
  refine ⟨B,hm,?_,?_⟩
  · let F x := (onSimplex (n+2) f x)^2
    have hi (q) (hq : q ∈ S) := variance_int f (hS q hq)
    have hu : Integrable (fun x => F x * gridError S x) volume := by
      simp_rw [gridError,Finset.mul_sum]
      exact integrable_finsetSum _ hi
    have ht : d * (∫ x in B,F x) ≤ ∫ x,F x*gridError S x := by
      rw [← integral_indicator hm,← integral_const_mul]
      apply integral_mono (((L2Simplex.integrable_sq_onSimplex f).indicator hm).const_mul _) hu
      intro x
      change d * B.indicator F x ≤ F x*gridError S x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx,mul_comm d]
        exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      · rw [indicator_of_notMem hx,mul_zero]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have he : (∫ x,F x*gridError S x) = ∑ q ∈ S, variance f q := by
      simp_rw [gridError,Finset.mul_sum]
      exact integral_finsetSum _ hi
    rw [he] at ht
    have hsum := Finset.sum_le_sum (s:=S) (fun q hq => (hn f hf q (hS q hq)).le)
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    have hb : r*((S.card:ℝ)+1) = d*η := div_mul_cancel₀ _ (by positivity)
    exact lt_of_mul_lt_mul_left (ht.trans_lt (hsum.trans_lt (by linarith))) hd.le
  · intro x hx q hq
    have hsmall (a : ℝ) (ha : a ∈ S) : |empirical a x - a| < ε/2 := by
      have hle : (empirical a x - a)^2 ≤ gridError S x :=
        Finset.single_le_sum (f:=fun t => (empirical t x - t)^2) (fun _ _ => sq_nonneg _) ha
      have hlt : gridError S x < (ε/2)^2 := lt_of_not_ge hx
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact hle.trans_lt hlt)
    obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := hgrid q hq
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (hsmall a ha)).1,(abs_lt.mp (hsmall b hb)).2,
      empirical_mono x h₁,empirical_mono x h₂]

end
end MaynardTaoAnalytic.Fock
