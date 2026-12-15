module

public import KyPlane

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

/-! The unscaled leading profile, in the normalization of the
simplex operator. -/
variable {n : ℕ} {B : ℝ}

def spike (n : ℕ) (t : ℝ) := √(freq n)/(1+freq n*max t 0)

lemma spike_pos (n : ℕ) (t : ℝ) : 0 ≤ spike n t := by
  have := freq_pos n
  unfold spike;positivity

lemma spike_bdd (n : ℕ) : BFn (spike n) := by
  have h := freq_pos n
  refine ⟨by unfold spike;fun_prop,_,sqrt_nonneg (freq n),fun t => ?_⟩
  rw [abs_of_nonneg (spike_pos _ _)]
  exact div_le_self (sqrt_nonneg _) (le_add_of_nonneg_right (by positivity))

lemma spike_active {t : ℝ} (n : ℕ) (ht : 0 ≤ t) :
    spike n t = √(freq n)/(1+freq n*t) := by
  rw [spike,max_eq_left ht]

def concentration (B : ℝ) (n : ℕ) :=
  ∫ t in Icc 0 (width B n),spike n t^2

lemma concentration_eq (s : Large B n) :
    concentration B n = 1-1/(1+2*B) := by
  have hb := freq_pos n
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (width B n)) :
      HasDerivAt (fun x => -(1:ℝ)/(1+freq n*x)) (spike n t^2) t := by
    rw [uIcc_of_le s.pos.le] at ht
    have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb.le ht.1)
    rw [spike_active n ht.1,div_pow,sq_sqrt hb.le]
    simpa using! (hasDerivAt_const t (-1:ℝ)).div
      (((hasDerivAt_id' t).const_mul (freq n)).const_add 1) hp.ne'
  rw [concentration,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le s.pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le s.pos.le).mpr
        ((spike_bdd n).sq.intervalInt _ _)),width_mul]
  norm_num
  ring

lemma concentration_upper (s : Large B n) : concentration B n ≤ 1 := by
  rw [concentration_eq s]
  have h := s.bpos
  exact sub_le_self _ (by positivity)

lemma concentration_bounds (s : Large B n) (hb : 1 ≤ B) :
    1/2 ≤ concentration B n ∧ concentration B n ≤ 1 := by
  rw [concentration_eq s]
  have hp := s.bpos
  have h : 1/(1+2*B) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hb])
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

namespace Wave

def target (u : Wave n) : Sheet (n+2) := fun t X => spike n t*u.focus X
def remnant (u : Wave n) := fun t => row u.raw t-u.target t
def err (B : ℝ) (u : Wave n) := ∫ t in Icc 0 (width B n),mass (u.remnant t)

lemma target_ok (u : Wave n) : Plane 1 u.target :=
  (Plane.const u.focus_fit).mul (spike_bdd _)

lemma remnant_ok (u : Wave n) : Plane 1 u.remnant :=
  (Plane.rows u.good).sub u.target_ok

lemma target_eq (u : Wave n) {t : ℝ} (ht : 0 ≤ t) (X : Vec (n+2)) :
    u.target t X = marginal u.raw X / Empirical.weight (dim n) (mid n) t := by
  have hb := sqrt_pos.mpr (freq_pos n)
  have hN := dim_pos n
  have hT := mid_pos n
  rw [target,focus,spike_active n ht,Empirical.weight]
  have hv : 0 < 1/dim n+mid n*t := by positivity
  have hw : 0 < 1+freq n*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (freq_pos _).le ht)
  field_simp
  unfold freq;ring

lemma residue_eq (B : ℝ) (u : Wave n) (i : Fin (n+3)) :
    residue i (dim n) (mid n) (width B n) u.raw = err B u := by
  have h (Y : Vec (n+2)) (x : ℝ) : u.raw (i.insertNth x Y) = row u.raw x Y :=
    u.above.insert i x Y
  have ht (Y : Vec (n+2)) : T_op i u.raw Y = marginal u.raw Y := by
    rw [T_op,u.good.trial.extended]
    simp only [marginal,h]
  rw [residue,err,u.remnant_ok.swap_mass]
  apply integral_congr_ae
  filter_upwards with Y
  refine setIntegral_congr_fun measurableSet_Icc fun t ht' => ?_
  rw [h,ht,remnant,Pi.sub_apply,u.target_eq ht'.1]

end Wave

end
end XorOpenProblems.Ky
