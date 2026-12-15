module

public import LadderTail

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Existence of the coefficient for the original simplex sieve. -/

/-- A lower bound and a one-sided comparison with vanishing error
suffice. No monotonicity of the sequence itself is assumed. -/
lemma one_sided {u e : ℕ → ℝ} (hu : ∀ᶠ n in atTop,0 ≤ u n)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,∀ m ≥ n,u m ≤ u n+e n) :
    ∃ β : ℝ,0 ≤ β ∧ Tendsto u atTop (𝓝 β) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and h)
  let S := (fun n => u n+e n) '' Set.Ici N
  have hn : S.Nonempty := ⟨_,N,by simp,rfl⟩
  have hb : 0 ∈ lowerBounds S := by
    rintro _ ⟨n,hn,rfl⟩
    exact (hN n hn).1.trans ((hN n hn).2 n le_rfl)
  let β := sInf S
  refine ⟨β,le_csInf hn hb,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_csInf_lt hn (show sInf S < β+ε from lt_add_of_pos_right _ hε)
  obtain ⟨n,hn,rfl⟩ := hz
  filter_upwards [eventually_ge_atTop n,he.eventually (gt_mem_nhds hε)] with m hm hm'
  have hl : β ≤ u m+e m := csInf_le ⟨0,hb⟩ ⟨m,le_trans hn hm,rfl⟩
  have hh : u m < β+ε := ((hN n hn).2 m hm).trans_lt hz'
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hl,hm'],by linarith only [hh]⟩

theorem exists_coefficient :
    ∃ β : ℝ, 0 ≤ β ∧ Tendsto excess atTop (𝓝 β) :=
  one_sided ((eventually_gt_atTop 0).mono fun n hn => excess_nn n hn)
    tail_zero eventual_comparison

def beta : ℝ := Classical.choose exists_coefficient

theorem coefficient_nn : 0 ≤ beta := (Classical.choose_spec exists_coefficient).1

theorem coefficient_limit :
    Tendsto (fun n : ℕ => log n*(Mk_val n-log n-sieveConstant)) atTop (𝓝 beta) :=
  (Classical.choose_spec exists_coefficient).2

theorem coefficient_floor :
    ∀ᶠ n : ℕ in atTop,beta ≤ excess n + 404000*(12*log (log n))^3/log n := by
  filter_upwards [eventual_comparison] with n hn
  exact le_of_tendsto (show Tendsto excess atTop (𝓝 beta) from coefficient_limit)
    ((eventually_ge_atTop n).mono fun _ hm => hn _ hm)

theorem expansion :
    (fun n : ℕ => Mk_val n-log n-sieveConstant-beta/log n)
      =o[atTop] (fun n : ℕ => (log n)⁻¹) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [logs_top.eventually (eventually_gt_atTop 0)] with n hn
    intro h
    exact ((inv_pos.mpr (show 0 < log n from hn)).ne' h).elim
  have h := coefficient_limit.sub_const beta
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [logs_top.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < log n at hn
  field_simp

end
end XorOpenProblems.Ladder
