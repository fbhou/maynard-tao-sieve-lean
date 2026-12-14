module

public import MaynardTaoAnalytic.CellDeficit

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform concentration for all normalized near maximizers. -/
open Topology Set
variable {k q : ℝ}

structure Near (F : ∀ n,L2Simplex (n+2)) : Prop where
  unit : ∀ n, ‖F n‖ = 1
  opt : Tendsto (fun n => deficit (F n)) atTop (𝓝 0)

variable {F : ∀ n,L2Simplex (n+2)}

theorem Near.square_loss (hF : Near F) (hk : 0 < k) :
    Tendsto (fun n => shortError (F n) k + (1/3)*variance (F n) (k/(1+k))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [near_top_estimate hk (by positivity : 0 < ε/2),
    hF.opt.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg (shortError_nonneg _ _)
    (mul_nonneg (by norm_num) (variance_nonneg _ _)))]
  linarith [hn _ (hF.unit n)]

theorem Near.short_part (hF : Near F) (hk : 0 < k) :
    Tendsto (fun n => shortError (F n) k) atTop (𝓝 0) :=
  squeeze_zero (fun _ => shortError_nonneg _ _) (fun _ =>
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (variance_nonneg _ _))) (hF.square_loss hk)

theorem Near.variance (hF : Near F) (hq : q ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => Fock.variance (F n) q) atTop (𝓝 0) := by
  let k := q/(1-q)
  have hk := div_pos hq.1 (sub_pos.mpr hq.2)
  have he : k/(1+k) = q := by
    have h := sub_pos.mpr hq.2
    have hk' : 0 < k := hk
    rw [div_eq_iff (by positivity)]
    unfold k;field_simp;ring
  have h := (hF.square_loss hk).const_mul 3
  rw [mul_zero,he] at h
  exact squeeze_zero (fun _ => variance_nonneg _ _) (fun n => by
    linarith [shortError_nonneg (F n) k]) h

/-- A measurable exceptional set of arbitrarily small squared mass
works simultaneously for every quantile, including the endpoints. -/
theorem empirical_uniform_all (hF : Near F) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Set (Vec (n+2)), MeasurableSet B ∧
      (∫ x in B, (onSimplex (n+2) (F n) x)^2) < η ∧
      ∀ x ∉ B, ∀ q ∈ Icc (0:ℝ) 1, |empirical q x - q| < ε := by
  obtain ⟨J,hJ,hgrid⟩ := cdf_grid (show 0 < ε/4 by positivity)
  let S := J.filter (fun q => q ∈ Ioo (0:ℝ) 1)
  let d := (ε/2)^2
  have hd : 0 < d := by unfold d;positivity
  have ht : Tendsto (fun n => ∑ t ∈ S, Fock.variance (F n) t) atTop (𝓝 0) := by
    have h := tendsto_finsetSum S (fun t h => hF.variance (q:=t) (Finset.mem_filter.mp h).2)
    simpa using h
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hd hη))] with n hn
  let B := {x : Vec (n+2) | d ≤ gridError S x}
  have hm : MeasurableSet B := measurableSet_le measurable_const (Finset.measurable_fun_sum _
    (fun t _ => ((empirical_meas n t).sub_const _).pow_const _))
  refine ⟨B,hm,?_,?_⟩
  · let G x := (onSimplex (n+2) (F n) x)^2
    have hi (t) (h : t ∈ S) := variance_int (F n) (hJ t (Finset.mem_filter.mp h).1)
    have hu : Integrable (fun x => G x * gridError S x) volume := by
      simp_rw [gridError,Finset.mul_sum]
      exact integrable_finsetSum _ hi
    have he : (∫ x,G x*gridError S x) = ∑ t ∈ S, Fock.variance (F n) t := by
      simp_rw [gridError,Finset.mul_sum]
      exact integral_finsetSum _ hi
    apply lt_of_mul_lt_mul_left _ hd.le
    refine lt_of_le_of_lt ?_ (he.trans_lt hn)
    rw [← integral_indicator hm,← integral_const_mul]
    refine integral_mono (((L2Simplex.integrable_sq_onSimplex (F n)).indicator hm).const_mul _) hu
      fun x => ?_
    change d * B.indicator G x ≤ G x*gridError S x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,mul_comm d]
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    · rw [indicator_of_notMem hx,mul_zero]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro x hx u hu
  have hsmall (t) (ht : t ∈ J) (h₀ : 0 < t) (h₁ : t < 1) : |empirical t x - t| < ε/2 := by
    have hi : t ∈ S := Finset.mem_filter.mpr ⟨ht,h₀,h₁⟩
    have hle : (empirical t x - t)^2 ≤ gridError S x :=
      Finset.single_le_sum (f:=fun t => (empirical t x - t)^2) (fun _ _ => sq_nonneg _) hi
    have hlt : gridError S x < (ε/2)^2 := lt_of_not_ge hx
    exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact hle.trans_lt hlt)
  have hlow (t) (h : t ∈ J) (he : t < 1) : t - ε/2 < empirical t x := by
    by_cases h₀ : 0 < t
    · linarith [(abs_lt.mp (hsmall t h h₀ he)).1]
    linarith [(empirical_range t x).1]
  have hhigh (t) (h : t ∈ J) (he : 0 < t) : empirical t x < t+ε/2 := by
    by_cases h₁ : t < 1
    · linarith [(abs_lt.mp (hsmall t h he h₁)).2]
    linarith [(empirical_range t x).2]
  let c := min (ε/4) (1/2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc' : c ≤ ε/4 := min_le_left _ _
  have hc1 : c ≤ 1/2 := min_le_right _ _
  rw [abs_lt]
  constructor
  · let r := min u (1-c)
    have hr : r ∈ Icc (0:ℝ) 1 :=
      ⟨le_min hu.1 (by linarith),(min_le_left _ _).trans hu.2⟩
    obtain ⟨a,ha,b,_,h₁,h₂,h₃⟩ := hgrid r hr
    have hrr : u-c ≤ r := le_min (by linarith) (by linarith [hu.2])
    have hr' : r ≤ 1-c := min_le_right _ _
    have ha' : a ≤ u := h₁.trans (min_le_left _ _)
    linarith [hlow a ha (by linarith),empirical_mono x ha']
  · let r := max u c
    have hr : r ∈ Icc (0:ℝ) 1 := ⟨hu.1.trans (le_max_left _ _),max_le hu.2 (by linarith)⟩
    obtain ⟨a,_,b,hb,h₁,h₂,h₃⟩ := hgrid r hr
    have hrr : r ≤ u+c := max_le (by linarith) (by linarith [hu.1])
    have hr' : c ≤ r := le_max_right _ _
    have hb' : u ≤ b := (le_max_left _ _).trans h₂
    linarith [hhigh b hb (by linarith),empirical_mono x hb']

end
end MaynardTaoAnalytic.Empirical
