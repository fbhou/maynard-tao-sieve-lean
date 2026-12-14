module

public import MaynardTaoAnalytic.DeficitScores

@[expose] public section
/-! Quantile integration and the large-coordinate test on an individual fiber. -/
namespace MaynardTaoAnalytic.Deficit
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section

def linearWeight (a L x : ℝ) := x+a*(L-x)
def qvar (a L x : ℝ) := x / linearWeight a L x
def dens (a L x : ℝ) := L / (linearWeight a L x)^2

variable {a L : ℝ}

lemma weight_pos (ha : 0 < a) (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 < linearWeight a L x := by
  unfold linearWeight
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,sub_zero,zero_add]; positivity
  exact add_pos_of_pos_of_nonneg h (mul_nonneg ha.le (sub_nonneg.mpr hx.2))

lemma dens_cont (ha : 0 < a) (hL : 0 < L) : ContinuousOn (dens a L) (Icc 0 L) :=
  continuousOn_const.div (by unfold linearWeight; fun_prop)
    (fun _ h => (sq_pos_of_pos (weight_pos ha hL h)).ne')

lemma qvar_cont (ha : 0 < a) (hL : 0 < L) : ContinuousOn (qvar a L) (Icc 0 L) :=
  continuousOn_id.div (by unfold linearWeight; fun_prop) (fun _ h => (weight_pos ha hL h).ne')

lemma qvar_deriv (ha : 0 < a) (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivAt (qvar a L) (a*dens a L x) x := by
  have hw : HasDerivAt (linearWeight a L) (1+a*(-1)) x :=
    (hasDerivAt_id' x).add (((hasDerivAt_id' x).const_sub L).const_mul a)
  convert (hasDerivAt_id' x).div hw (weight_pos ha hL hx).ne' using 1
  · funext z; rfl
  · unfold dens linearWeight; ring

theorem density_moment (ha : 0 < a) (hL : 0 < L) (k : ℕ) :
    (∫ x in Icc 0 L, dens a L x * qvar a L x ^ k) = 1/(((k:ℝ)+1)*a) := by
  let f (x : ℝ) := qvar a L x ^ (k+1) / (((k:ℝ)+1)*a)
  have hd (x : ℝ) (hx : x ∈ uIcc 0 L) : HasDerivAt f (dens a L x*qvar a L x^k) x := by
    rw [uIcc_of_le hL.le] at hx
    convert ((qvar_deriv ha hL hx).pow (k+1)).div_const (((k:ℝ)+1)*a) using 1
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp
  have hi := (dens_cont ha hL).mul ((qvar_cont ha hL).pow k)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le]; exact hi.integrableOn_Icc)]
  have hq : qvar a L L = 1 := by unfold qvar linearWeight; simp [hL.ne']
  simp [f,hq,show qvar a L 0 = 0 by simp [qvar]]

lemma density_total (ha : 0 < a) (hL : 0 < L) :
    (∫ x in Icc 0 L, dens a L x) = 1/a := by simpa using density_moment ha hL 0

lemma density_centered (ha : 0 < a) (hL : 0 < L) (A B : ℝ) :
    (∫ x in Icc 0 L, dens a L x * mainTerm A B (qvar a L x)) = 0 := by
  let f (k : ℕ) (x : ℝ) := dens a L x * qvar a L x^k
  have hi (k : ℕ) : IntegrableOn (f k) (Icc 0 L) volume :=
    ((dens_cont ha hL).mul ((qvar_cont ha hL).pow k)).integrableOn_Icc
  let b := A-1/2
  let c := B-1/6
  have he : (fun x => dens a L x * mainTerm A B (qvar a L x)) =
      fun x => (b+c)*f 1 x - c*f 2 x - (b/2+c/6)*f 0 x := by
    ext x; unfold f b c mainTerm curve; ring
  rw [he, integral_sub (f := fun x => (b+c)*f 1 x - c*f 2 x)
      (((hi 1).const_mul _).sub ((hi 2).const_mul _)) ((hi 0).const_mul _),
    integral_sub ((hi 1).const_mul _) ((hi 2).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  unfold f
  rw [density_moment ha hL 0, density_moment ha hL 1, density_moment ha hL 2]
  push_cast
  field_simp
  ring

lemma density_t2 (ha : 0 < a) (hL : 0 < L) :
    (∫ x in Icc 0 L, dens a L x * (x/L)^2) ≤ 1 := by
  have hi : IntegrableOn (fun x : ℝ => dens a L x * (x/L)^2) (Icc 0 L) volume :=
    ((dens_cont ha hL).mul ((continuousOn_id.div_const L).pow 2)).integrableOn_Icc
  calc
    _ ≤ ∫ _x in Icc 0 L, 1/L := by
      refine setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc fun x hx => ?_
      have hw := weight_pos ha hL hx
      have hle : x ≤ linearWeight a L x :=
        le_add_of_nonneg_right (mul_nonneg ha.le (sub_nonneg.mpr hx.2))
      unfold dens
      field_simp
      exact pow_le_pow_left₀ hx.1 hle _
    _ = 1 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hL.le, mul_one_div, div_self hL.ne']

lemma density_bump (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 < L) :
    1/1000 ≤ ∫ x in Icc 0 L, dens a L x * bump (x/L) := by
  let I := Icc (5*L/8) (3*L/4)
  let f (x : ℝ) := dens a L x * bump (x/L)
  have hi : IntegrableOn f (Icc 0 L) volume :=
    ((dens_cont ha hL).mul (show ContinuousOn (fun x => bump (x/L)) _ by unfold bump; fun_prop)).integrableOn_Icc
  have hsub : I ⊆ Icc 0 L := Icc_subset_Icc (by linarith) (by linarith)
  calc
    _ ≤ ∫ _x in I, 1/(64*L) := by
      unfold I
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      field_simp; linarith
    _ ≤ ∫ x in I, f x := by
      refine setIntegral_mono_on (integrableOn_const (by unfold I; simp)) (hi.mono_set hsub)
        measurableSet_Icc fun x hx => ?_
      have hw := weight_pos ha hL (hsub hx)
      have hw' : linearWeight a L x ≤ L := by
        unfold linearWeight; nlinarith [(hsub hx).2]
      have hd : 1/L ≤ dens a L x := by
        unfold dens; field_simp
        exact pow_le_pow_left₀ hw.le hw' _
      have ht : 5/8 ≤ x/L := (le_div_iff₀ hL).mpr (by linarith [hx.1])
      have ht' : x/L ≤ 3/4 := (div_le_iff₀ hL).mpr (by linarith [hx.2])
      have hb : (1/8:ℝ)*(1/8) ≤ bump (x/L) :=
        mul_le_mul (le_max_of_le_right (by linarith)) (le_max_of_le_right (by linarith))
          (by norm_num) (le_max_left _ _)
      exact le_trans (le_of_eq (by ring : 1/(64*L) = 1/L*((1/8)*(1/8))))
        (mul_le_mul hd hb (by norm_num) (by unfold dens; positivity))
    _ ≤ _ := setIntegral_mono_set hi
      (Eventually.of_forall fun x => show 0 ≤ f x by unfold f dens bump; positivity) (Eventually.of_forall fun _ => @hsub _)

end
end MaynardTaoAnalytic.Deficit
