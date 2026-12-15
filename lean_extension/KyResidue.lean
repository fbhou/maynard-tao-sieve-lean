module

public import KySpike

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

/-! For a signed eigenfunction the equal residues in the empirical
cell estimate are exactly the same squared error. -/
variable {n : ℕ} {B : ℝ}
namespace Wave

lemma err_nn (B : ℝ) (u : Wave n) : 0 ≤ err B u := integral_nonneg fun _ => mass_pos _

lemma err_bound (hb : 1 ≤ B) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop,∀ u : Wave n,err B u ≤ u.lost+5*ε := by
  have hk : 0 < 2*B := by linarith
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (bill_penalty hk he he')] with n hn
  intro u
  have ht := mid_pos n
  have hd := dim_pos n
  have hf := u.good.trial
  have hc := cell_energy hf hd ht hk hn.1
  have hi := bill_int hf hd ht hk
  have hj : (∫ x,Empirical.bill (dim n) (mid n) (2*B) x*u.raw x^2) ≤
      5*ε*(∫ x,u.raw x^2) := by
    rw [←integral_const_mul]
    apply integral_mono hi (hf.sq.const_mul _)
    intro x
    by_cases hz : u.raw x = 0
    · simp [hz]
    have hx := hf.supp x hz
    have hu := hn.2 x hx
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact le_trans (le_add_of_nonneg_right (by positivity)) hu

  have hx := hc.trans hj
  have hr (i : Fin (n+3)) :
      residue i (dim n) (mid n) (2*B/(dim n*mid n)) u.raw = err B u := residue_eq _ u _
  simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,u.power] at hx
  have hm : (∫ x,u.raw x^2) = 1 := u.norm
  rw [hm,show (↑(n+3:ℕ):ℝ) = dim n from rfl,one_div,inv_mul_cancel_left₀ hd.ne'] at hx
  unfold lost
  linarith only [hx]

theorem err_limit (hb : 1 ≤ B) (u : ∀ n,Wave n) :
    Tendsto (fun n => err B (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [err_bound hb (lt_min (by positivity : 0 < ε/12) zero_lt_one)
    (min_le_right _ _),(loss_zero u).eventually (gt_mem_nhds
      (by positivity : 0 < ε/2))] with n hn hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (err_nn _ _)]
  linarith only [hn (u n),hv,min_le_left (ε/12) 1,he]

end Wave

end
end XorOpenProblems.Ky
