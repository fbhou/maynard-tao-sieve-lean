module

public import KyFubini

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

/-! Exact rescaling of the deletion form. Its integral over short
sections is small at the scale needed for the second difference. -/
variable {j n : ℕ} {r t B : ℝ}

lemma op_scale (hr : 0 < r) (F : Vec j → ℝ) (X : Vec j) :
    op F (r • X) = r*op (rescaled r F) X := by
  have he : shift (n:=j) 0 r = fun Y => r • Y := by ext;simp [shift]
  rw [op,op,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := line_shift 0 hr i X F
  rw [he] at h
  exact h

lemma D_scale (hr : 0 < r) (F : Vec j → ℝ) (X : Vec j) (lam T : ℝ) :
    D lam F (r • X) =
    (lam-r*T)*rescaled r F X+r*D T (rescaled r F) X := by
  rw [Signed.D,op_scale hr,Signed.D,rescaled]
  ring

lemma E_scale {F : Vec j → ℝ} (hf : Fit r F) (hr : 0 < r) (lam T : ℝ) :
    E lam F F = (lam-r*T)*mass F + r^(j+1)*E T (rescaled r F) (rescaled r F) := by
  have hg := rescaled_fit hf hr
  rw [E,scale_integral hr]
  have hi := hg.square.const_mul (lam-r*T)
  have hj := (E_int T hg hg).const_mul r
  rw [rescaled_mass hr F,E,mass,pow_succ,
    mul_assoc (r^j) r,←mul_assoc (lam-r*T),mul_comm (lam-r*T) (r^j),
    mul_assoc (r^j) (lam-r*T),←mul_add,←integral_const_mul (lam-r*T),
    ←integral_const_mul r,←integral_add hi hj]
  apply congrArg (r^j * ·)
  apply integral_congr_ae
  filter_upwards with X
  rw [D_scale hr F X lam T]
  change rescaled r F X * _ = _
  ring

lemma normalized_equation (s : Large B n) (u : Wave n)
    (ht : t ∈ Icc 0 (width B n)) {Z : Vec (n+2)} (hz : Z ∈ simplex (n+2)) :
    marginal u.raw ((1-t) • Z) =
      (u.lam-(1-t)*mid n)*pull u t Z + (1-t)*D (mid n) (pull u t) Z := by
  have hr : 0 < 1-t := by linarith only [s.short,ht.2]
  have hv := (mem_scaledSimplex_smul hr _).mpr hz
  rw [pull_at s u ht]
  exact (u.above.layer_eq ht.1 _ hv).symm.trans
    (D_scale hr (row u.raw t) Z u.lam (mid n))

def fee (u : Wave n) (t : ℝ) := E (mid n) (pull u t) (pull u t)

lemma fee_bdd (u : Wave n) : BFn (fee u) :=
  ((pull_plane u).energy2 (pull_plane u) (mid n)).comp
    (u:=fun x : ℝ => (x,x)) (measurable_id.prodMk measurable_id)

lemma fee_nn (u : Wave n) (t : ℝ) : 0 ≤ fee u t := by
  have hf := (pull_plane u).fit t
  have h := energy_cs (show Mk_val (n+2) ≤ mid n from Mk_val_mono (by omega)) hf hf
  unfold fee
  linarith only [abs_nonneg (E (mid n) (pull u t) (pull u t)),h]

lemma fee_point (s : Large B n) (u : Wave n) (ht : t ∈ Icc 0 (width B n)) :
    fee u t ≤ 2*(mid n+1/dim n*mass (row u.raw t)) := by
  have hr : 0 < 1-t := by linarith only [s.short,ht.2]
  have h := u.above.energy_le ht.1
  change E u.lam (row u.raw t) (row u.raw t) ≤ u.lam at h
  rw [E_scale (u.good.row t) hr u.lam (mid n),←pull_at s u ht] at h
  have hx : (1-t)*mid n-u.lam ≤ 1/dim n := by
    have he := u.loss_bound.2
    unfold Wave.lost at he
    linarith only [he,mul_nonneg ht.1 (mid_pos n).le]
  have hh := mul_le_mul_of_nonneg_right hx (mass_pos (row u.raw t))
  have hk := mul_le_mul_of_nonneg_right (power_range s ht le_rfl).1 (fee_nn u t)
  unfold fee at hk ⊢
  linarith only [h,u.upper,hh,hk]

end
end XorOpenProblems.Ky
