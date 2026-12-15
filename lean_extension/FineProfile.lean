module

public import FineBill
public import KyResidue

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finer short-coordinate profile, uniform even on the signed waves
above the deletion threshold. -/
variable {n : ℕ} {B ε : ℝ}

lemma power_over_dim (j : ℕ) :
    Tendsto (fun n : ℕ => mid n^j / dim n) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp mid_top).mul_const (exp 1)
  rw [zero_mul] at h
  apply squeeze_zero (fun n => div_nonneg (pow_nonneg (mid_pos n).le _) (dim_pos n).le) _ h
  intro n
  have hu : mid n ≤ log (dim n)+1 := Ladder.universal_top (n:=n+3) (by omega)
  change _ ≤ mid n^j*exp (-mid n)*exp 1
  rw [div_eq_mul_inv,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mid_pos n).le _)
  rw [← exp_log (dim_pos n),← exp_neg,Real.exp_le_exp]
  linarith only [hu]

lemma mid_over_dim : Tendsto (fun n : ℕ => mid n / dim n) atTop (𝓝 0) := by
  simpa only [pow_one] using power_over_dim 1

lemma profile_uniform (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ n in atTop,∀ u : Wave n, mid n*Wave.err B u ≤ ε := by
  have hk : 0 < 2*B := by positivity
  filter_upwards [fine_bill hk (by positivity : 0 < ε/2),
    mid_over_dim.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn hs
  intro u
  have ht := mid_pos n
  have hd := dim_pos n
  have hf := u.good.trial
  have hc := cell_energy hf hd ht hk hn.1
  have hi := bill_int hf hd ht hk
  have hj : mid n*(∫ x,Empirical.bill (dim n) (mid n) (2*B) x*u.raw x^2) ≤
      ε/2*(∫ x,u.raw x^2) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_mono (hi.const_mul _) (hf.sq.const_mul _)
    intro x
    by_cases hz : u.raw x = 0
    · simp [hz]
    dsimp only
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hn.2 x (hf.supp x hz)) (sq_nonneg _)
  have hx := (mul_le_mul_of_nonneg_left hc ht.le).trans hj
  have hr (i : Fin (n+3)) :
      residue i (dim n) (mid n) (2*B/(dim n*mid n)) u.raw = Wave.err B u :=
    Wave.residue_eq _ u _
  simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,u.power] at hx
  have hm : (∫ x,u.raw x^2) = 1 := u.norm
  rw [hm,show (↑(n+3:ℕ):ℝ) = dim n from rfl,one_div,inv_mul_cancel_left₀ hd.ne'] at hx
  have hh := mul_le_mul_of_nonneg_left u.loss_bound.2 ht.le
  rw [Wave.lost,←mul_div_assoc,mul_one] at hh
  linarith only [hx,hh,hs]

theorem fine_profile (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (fun n => mid n*Wave.err B (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [profile_uniform hb (by positivity : 0 < ε/2)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (mid_pos n).le (Wave.err_nn _ _))]
  exact (hn (u n)).trans_lt (by linarith only [he])

end
end XorOpenProblems.Transition
