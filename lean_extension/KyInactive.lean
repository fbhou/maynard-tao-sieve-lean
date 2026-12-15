module

public import KyLimit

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

/-! Where the second level is the threshold, two ordinary norm
curvatures suffice. -/

lemma inactive_gap (n : ℕ) (h : ¬ Active n) :
    gap (n+1) = mid n-Mk_val (n+2) := by
  have he : second (n+1) ≤ Mk_val (n+2) := le_of_not_gt h
  refine le_antisymm (two_sided (n+1)).2.1 ?_
  rw [gap_eq,mid]
  exact sub_le_sub le_rfl he

lemma inactive_point (n : ℕ) (h : ¬ Active n) :
    bend n ≤ dim n^2*(adjacentIncrement n-adjacentIncrement (n+1))+
      dim n^2*(adjacentIncrement (n+1)-adjacentIncrement (n+2)) := by
  rw [bend,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [leftCost,rightCost,inactive_gap n h,mid,adjacentIncrement]
  have h₁ : gap n ≤ Mk_val (n+2)-Mk_val (n+1) := (two_sided n).2.1
  have h₂ : gap (n+2) ≤ Mk_val (n+4)-Mk_val (n+3) := (two_sided (n+2)).2.1
  linarith only [h₁,h₂]

lemma ratio_dim :
    Tendsto (fun n : ℕ => dim n/((n:ℝ)+2)) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_add 1
  rw [add_zero] at h
  refine h.congr fun n => ?_
  unfold dim
  push_cast
  field_simp
  ring

lemma inactive_bound {C : ℝ} (hc : 4 < C) :
    ∀ᶠ n in atTop,¬Active n → bend n ≤ C := by
  let q := 1+C/4
  have hq : 2 < q := by unfold q;linarith
  have hl := ((ratio_dim.pow 2).mul_const q).add_const q
  rw [one_pow,one_mul] at hl
  have h₀ := Fock.refined_eventually q hq
  filter_upwards [h₀,(tendsto_add_atTop_nat 1).eventually h₀,
    hl.eventually (gt_mem_nhds (show q+q < C by unfold q; linarith))] with n ha hb hd
  intro hn
  have hh : dim n^2*(adjacentIncrement (n+1)-adjacentIncrement (n+2)) ≤ q := by
    rw [show dim n = (↑(n+1:ℕ):ℝ)+2 by unfold dim;push_cast;ring]
    exact hb
  have hg : dim n^2*(adjacentIncrement n-adjacentIncrement (n+1)) ≤
      (dim n/((n:ℝ)+2))^2*q := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha
      (sq_nonneg (dim n/((n:ℝ)+2))))
    field_simp
  exact (inactive_point n hn).trans ((add_le_add hg hh).trans (le_of_lt hd))

lemma bend_step (n : ℕ) :
    bend n = -((↑(n+2:ℕ):ℝ)+1)^2*
      Variation.step (Variation.step (Variation.levelSum 2 gamma)) (n+2) := by
  simp only [bend,leftCost,rightCost,dim,mid,Variation.step,Variation.levelSum,gamma]
  push_cast
  ring

theorem curvature_from_active
    (h : ∀ C : ℝ,4 < C → ∀ᶠ n in indices,bend n ≤ C) : Variation.TwoLevel := by
  intro ε he
  let C := (2+ε)*2
  have hc : 4 < C := by unfold C;linarith
  have hh := h C hc
  rw [indices,Filter.eventually_inf_principal] at hh
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hh.and (inactive_bound hc))
  filter_upwards [eventually_ge_atTop (K+2)] with j hj
  obtain ⟨n,rfl⟩ : ∃ n,j=n+2 := ⟨j-2,by omega⟩
  obtain ⟨h₁,h₂⟩ := hK n (by omega)
  have hv : bend n ≤ C := by
    by_cases hp : Active n
    · exact h₁ hp
    exact h₂ hp
  rw [bend_step] at hv
  unfold C at hv
  linarith only [hv]

end
end XorOpenProblems.Ky
