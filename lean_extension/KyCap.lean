module

public import KyTrace

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Use the previously proved one-sided window estimate to control
the difference of the two gaps that occurs in the Gram correction. -/

def dropBound (n : ℕ) := √(charge (n+1))+gap (n+2)

lemma drop_le (n : ℕ) :
    dim n*gap (n+1)-dim n*gap (n+2) ≤ dropBound n := by
  have h₁ := (deficit_bounds (n+1)).1.le.trans (deficit_bounds _).2.1
  have h₂ := one_step (n+1)
  have he : gapDeficit (n+2)-gapDeficit (n+1) ≤ √(charge (n+1)) := by
    rcases le_total (gapDeficit (n+2)) (gapDeficit (n+1)) with h|h
    · exact (sub_nonpos.mpr h).trans (sqrt_nonneg _)
    exact Real.le_sqrt_of_sq_le (by
      linarith only [h₂,sq_nonneg (variation (n+1)),mul_nonneg h₁ (sub_nonneg.mpr h)])
  unfold gapDeficit at he
  unfold dim dropBound
  push_cast at he ⊢
  linarith only [he]

lemma dim_top : Tendsto dim atTop atTop :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 3)

lemma step_sizes (n : ℕ) :
    dim n*gap (n+2) ∈ Icc (0:ℝ) 1 ∧
    dim n*(Mk_val (n+4)-mid n) ∈ Icc (0:ℝ) 1 := by
  have he := two_sided (n+2)
  have hn := dim_pos n
  have hv : 0 ≤ gap (n+2) := he.1.le
  have hh : dim n*(Mk_val (n+4)-mid n) ≤ 1 := by
    rw [mid,mul_comm]
    have h := (lt_div_iff₀ (by positivity : 0 < (↑(n+4:ℕ):ℝ))).mp he.2.2
    have hm : dim n ≤ (↑(n+4:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    have hl : 0 ≤ Mk_val (n+4)-Mk_val (n+3) := hv.trans he.2.1
    exact (mul_le_mul_of_nonneg_left hm hl).trans h.le
  exact ⟨⟨mul_nonneg hn.le hv,(mul_le_mul_of_nonneg_left he.2.1 hn.le).trans hh⟩,
    mul_nonneg hn.le (hv.trans he.2.1),hh⟩

lemma drop_limit : Tendsto dropBound atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n => incrementDeficit (n+2)) atTop (𝓝 0) := by
    have h := ((pointwise_increment.comp (tendsto_add_atTop_nat 2))).const_sub 1
    rw [sub_self] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply,incrementDeficit,adjacentIncrement,Nat.cast_add,
      Nat.cast_ofNat]
  have h₁ := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop dim_top
  have h₂ : Tendsto (fun n => gap (n+2)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (gap_pos _).le)
      (fun n => (le_div_iff₀ (dim_pos n)).mpr
        (by rw [mul_comm];exact (step_sizes n).1.2)) h₁
  have hz := (((h₀.const_mul 4).add (h₁.pow 2)).sqrt).add h₂
  rw [mul_zero,zero_pow two_ne_zero,add_zero,add_zero,sqrt_zero] at hz
  exact hz

namespace Tests
variable {n : ℕ} {ρ e : ℝ} {s : Tests n}

def limitCost (s : Tests n) (ρ e : ℝ) :=
  s.G.a*ρ*dropBound n + |s.G.a*ρ-s.G.tr s.K+s.Q*s.G.det| +
    |s.G.tr s.K|+(1/2-ρ)*(s.G.a+s.G.c)+s.traceError e

lemma bound (ha : s.admissible) (he : s.estimates ρ e) (hp : 0 ≤ ρ) :
    s.G.det*bend n ≤ s.limitCost ρ e := by
  have h := (trace_lower ha).trans (trace_upper ha.1 he)
  have hv := (step_sizes n).1
  have hh := (step_sizes n).2
  have ht : dim n*(Mk_val (n+4)-mid n)*s.G.tr s.K ≤ |s.G.tr s.K| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hh.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hh.2)
  let r := s.G.a*ρ-s.G.tr s.K+s.Q*s.G.det
  have hr : dim n*gap (n+2)*r ≤ |r| :=
    (mul_le_mul_of_nonneg_left (le_abs_self r) hv.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hv.2)
  unfold limitCost
  unfold r at hr
  linarith only [h,ht,hr,mul_le_mul_of_nonneg_left (drop_le n) (mul_nonneg ha.1.1.le hp)]
end Tests

end
end XorOpenProblems.Ky
