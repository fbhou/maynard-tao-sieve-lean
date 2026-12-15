module

public import FineProfile
public import KyFubini

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Shrinking the rescaled insertion window. A weighted Young
inequality avoids any division by a pointwise eigenfunction. -/
variable {n j : ℕ} {B t : ℝ}

lemma overlap_pos (hb : 0 < B) : 0 < overlap B := by
  have hc := ((phi_cont B).pow 2).continuousOn.integrableOn_Icc (a:=0) (b:=2*B) (μ:=volume)
  refine (rho_pos hb).trans_le (setIntegral_mono_on hc
    (overlap_cont B).integrableOn_Icc measurableSet_Icc fun t ht => ?_)
  have hp : 0 < 1+t := add_pos_of_pos_of_nonneg zero_lt_one ht.1
  have hx : phi B t ≤ 1/(1+t) := by
    rw [one_div]
    exact (phi_le _ ht.1).trans (pow_le_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right ht.1)) (by decide))
  rw [sq,←mul_one_div]
  exact mul_le_mul_of_nonneg_left hx (phi_nn _ _)

lemma amplitude_pos (s : Large B n) : 0 < amplitude B n :=
  (mul_pos (show 0 < 1-dim n*Ky.width B n by linarith only [s.bound])
    (overlap_pos s.bpos)).trans_le (amplitude_bounds s).1

lemma weight_spike (s : Large B n) (ht : t ∈ Icc 0 (Ky.width B n)) :
    Ky.weight B n t ≤ spike n t := by
  refine (weight_limits s ht).2.trans ?_
  rw [win_at _ _ ht.1,spike_active _ ht.1,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have hh := mul_nonneg (freq_pos n).le ht.1
  have hp : 0 < 1+freq n*t := add_pos_of_pos_of_nonneg zero_lt_one hh
  exact (phi_le _ hh).trans (pow_le_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hh)) (by decide))

lemma scaled_dot {f g : Vec j → ℝ} (hf : Fit 1 f) (hg : Fit 1 g) (a p : ℝ) :
    2*a*p*dot f g ≤ a^2*mass f+p^2*mass g := by
  have h := sq_nonneg ‖a • vector f - p • vector g‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,vector_mass hf,vector_mass hg,
    vector_dot hf hg] at h
  linarith only [h]

lemma off_dot (s : Large B n) (u : Wave n) {g : Vec (n+2) → ℝ} (hg : Fit 1 g)
    (ht : t ∈ Icc 0 (Ky.width B n)) :
    let a := amplitude B n
    let w := Ky.weight B n t
    let p := spike n t
    2*a*dot (fun X => w*offProfile u t X) g ≤
      4*a^2*mass (u.remnant t)+(2*a^2*modulus B u+mass g)*(w*p) := by
  intro a w p
  have hw : 0 ≤ w := (weight_limits s ht).1
  have ht' : w ≤ p := weight_spike s ht
  have hp : 0 < p := by
    rw [show p = _ from spike_active n ht.1]
    have := freq_pos n
    have := ht.1
    positivity
  have h₁ := mul_le_mul_of_nonneg_left
    (scaled_dot ((off_plane u).fit t) hg a p) hw
  have z : mass (offProfile u t) ≤ 4*mass (u.remnant t)+2*modulus B u*p^2 := off_point u s ht
  have h₂ := mul_le_mul_of_nonneg_left z
    (mul_nonneg hw (sq_nonneg a))
  rw [dot_scale]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht'
    (mul_nonneg (sq_nonneg a) (mass_pos (u.remnant t)))]

end
end XorOpenProblems.Transition
