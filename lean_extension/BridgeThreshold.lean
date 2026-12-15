module

public import BridgeScale

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The exact critical weight, with an explicit polynomial consequence.
Index n denotes d=n+2 old positions throughout. -/
open Real
variable {n : ℕ} {q m N : ℝ}

def critical (n : ℕ) : ℝ := sSup {q | Stable n q}

theorem critical_spec (n : ℕ) :
    (Marked.charge (units_pos (n+2)))⁻¹ ≤ critical n ∧
    0 < critical n ∧ critical n ≤ 1 ∧
    ∀ q : ℝ, Stable n q ↔ 0 < q ∧ q ≤ critical n := by
  obtain ⟨k,hk,h₁,h₂⟩ := critical_weight (units_pos (n+2))
  have hp := (inv_pos.mpr (charge_pos (units_pos (n+2)))).trans_le hk
  have ht : IsGreatest {q | Stable n q} k := by
    refine ⟨⟨hp,(h₂ k hp).mpr le_rfl⟩,?_⟩
    rintro q ⟨hq,hs⟩
    exact (h₂ q hq).mp hs
  have he : critical n = k := ht.csSup_eq
  rw [he]
  refine ⟨hk,hp,h₁ 0,fun q => ?_⟩
  constructor
  · rintro ⟨hq,hs⟩
    exact ⟨hq,(h₂ q hq).mp hs⟩
  exact fun h => ⟨h.1,(h₂ q h.1).mpr h.2⟩

lemma at_threshold (n : ℕ) : Stable n (critical n) :=
  ((critical_spec n).2.2.2 _).mpr ⟨(critical_spec n).2.1,le_rfl⟩

lemma stable_spectrum (hq : 0 < q) :
    Stable n q ↔
      spectrum ℝ (A_u (Fin.snoc (units (n+2)) q)) ∩ Ioi (Mk_val (n+2)) =
        {M_var (Fin.snoc (units (n+2)) q)} ∧
      spectralGap (snoc_positive (units_pos (n+2)) hq) =
        M_var (Fin.snoc (units (n+2)) q)-Mk_val (n+2) := by
  refine Iff.trans ?_ (equality_iff (units_pos (n+2)) hq)
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hq,h⟩⟩

theorem quantitative (hs : Scales n N m) (ht : Stable n q) (hQ : 1/q ≤ log N) :
    exp (-(74+1/q)) * m * N^(-(1+1/q)) ≤ gap n := by
  have hq : 0 < q := ht.choose
  have hM : 0 < m := zero_lt_one.trans_le hs.large.2.1
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hs.large.1
  have hg := gap_pos n
  have h := scale_bound hs rfl ht hQ
  rw [Real.log_div hM.ne' hg.ne'] at h
  rw [←Real.log_le_log_iff (by positivity) hg,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hM.ne',Real.log_exp,Real.log_rpow hn]
  have hu := div_le_div_of_nonneg_right hs.upper hq.le
  simp only [div_eq_mul_inv] at h hu ⊢
  linarith only [h,hu]

theorem fixed_weight (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Stable n q →
      exp (-(74+1/q)) * Mk_val (n+2) * (↑(n+2:ℕ):ℝ)^(-(1+1/q)) ≤ gap n := by
  have ht := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2))
  filter_upwards [scale_limit,ht.eventually (eventually_ge_atTop (1/q))] with n hn hp
  exact fun h => quantitative hn h hp

lemma reverse_scale {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hs : Scales n N m) (he : -log c ≤ log N)
    (hg : c*N^(-C) ≤ gap n) : Stable n (1/(2*(C+4))) := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hs.large.1
  have hm : 0 < m := zero_lt_one.trans_le hs.large.2.1
  have h := log_le_log (by positivity : 0 < c*N^(-C)) hg
  rw [Real.log_mul hc.ne' (by positivity),Real.log_rpow hn] at h
  have hlog : 1+log (m/gap n) ≤ (C+4)*log N := by
    rw [Real.log_div hm.ne' (gap_pos n).ne']
    linarith only [h,he,hs.size,hs.upper,log_le_sub_one_of_pos hm]
  have hbound : 1/(2*(C+4))*Marked.charge (units_pos (n+2)) ≤ 1 := by
    change 1/(2*(C+4))*((1+log (Mk_val (n+2)/gap n))/Mk_val (n+2)) ≤ 1
    rw [←hs.norm,←mul_div_assoc,div_le_one hm,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [hlog,mul_le_mul_of_nonneg_left
      (show log N ≤ 2*m by linarith [hs.lower,hs.size]) (show 0 ≤ C+4 by positivity)]
  exact ⟨by positivity,small_second (units_pos (n+2)) (by positivity) hbound⟩

/-- Equivalence with an unspecified positive exponent; all inputs come
from the simplex library. This is not an unconditional polynomial bound. -/
theorem polynomial_iff :
    (∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        c*(↑(n+2:ℕ):ℝ)^(-C) ≤ gap n) ↔
    (∃ q : ℝ,0 < q ∧ ∀ᶠ n : ℕ in atTop, q ≤ critical n) := by
  constructor
  · rintro ⟨c,C,hc,hC,hg⟩
    refine ⟨1/(2*(C+4)),by positivity,?_⟩
    have ht := tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2))
    filter_upwards [scale_limit,ht.eventually (eventually_ge_atTop (-log c)),hg] with n hn he hx
    exact (((critical_spec n).2.2.2 _).mp (reverse_scale hc hC hn he hx)).2
  rintro ⟨q,hq,hw⟩
  refine ⟨exp (-(74+1/q)),1+1/q,exp_pos _,by positivity,?_⟩
  filter_upwards [hw,fixed_weight q,scale_limit] with n hn hp hs
  have ht := hp (((critical_spec n).2.2.2 q).mpr ⟨hq,hn⟩)
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (exp_pos _).le hs.large.2.1) (by positivity)).trans ht

end
end XorOpenProblems.Bridge
