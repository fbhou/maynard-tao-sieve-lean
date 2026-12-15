module

public import FineWindow

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! In the normalized contraction estimate the small window loses
only its first power. The fine profile is used at two fixed scales. -/
variable {n : ℕ} {B ε : ℝ}

lemma off_integral (s : Large B n) (u : Wave n) :
    let a := amplitude B n
    mass (shrink B u-a • u.focus) ≤ 4*a*Wave.err B u+2*a^2*modulus B u := by
  intro a
  let g := shrink B u-a • u.focus
  have hg : Fit 1 g := fit_sub (shrink_fit s u) (u.focus_fit.scale _)
  let P : Sheet (n+2) := fun t X => Ky.weight B n t * offProfile u t X
  have hp : Plane 1 P := (off_plane u).mul (weight_bdd s)
  have he : g = Ky.average P (Ky.width B n) := by
    ext X
    have hv := ((weight_bdd s).mul ((pull_plane u).evaluate X)).intervalInt 0 (Ky.width B n)
    have ht := (((weight_bdd s).mul (spike_bdd n)).intervalInt 0 (Ky.width B n)).integrable.mul_const
      (u.focus X)
    simp only [g,P,a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,shrink,foldIn,Ky.average,offProfile,
      Wave.target,mul_sub,←mul_assoc (Ky.weight B n _) (spike n _),amplitude]
    rw [integral_sub hv ht,integral_mul_const]
  have hi : IntegrableOn (fun t => dot (P t) g) (Icc 0 (Ky.width B n)) :=
    ((hp.dot2 (Plane.const hg)).comp (u:=fun t : ℝ => (t,0)) (by fun_prop)).intervalInt _ _
  have hj := (u.remnant_ok.sq_int 0 (Ky.width B n)).integrable.const_mul (4*a^2)
  have hk := (((weight_bdd s).mul (spike_bdd n)).intervalInt 0 (Ky.width B n)).integrable.const_mul
    (2*a^2*modulus B u+mass g)
  have hh := setIntegral_mono_on (hi.integrable.const_mul (2*a))
    (hj.add hk) measurableSet_Icc (fun _ ht => off_dot s u hg ht)
  have hmass : (∫ t in Icc 0 (Ky.width B n),dot (P t) g) = mass g := by
    rw [←hp.average_dot _ hg.toBFn,←he,dot_self]
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,hmass,integral_add hj hk,integral_const_mul,integral_const_mul] at hh
  change 2*a*mass g ≤ 4*a^2*Wave.err B u+(2*a^2*modulus B u+mass g)*a at hh
  change mass g ≤ _
  apply (mul_le_mul_iff_right₀ (show 0 < a from amplitude_pos s)).mp
  linarith only [hh]

lemma contraction_error (s : Large B n) (u : Wave n) :
    mid n*‖smaller B u-expected B u‖^2 ≤
      4*overlap B*(mid n*Wave.err B u) +
      2*(overlap B)^2*(16*(mid n*Wave.err 1 u)+16512*B) := by
  have hp := mid_pos n
  have hv := off_integral s u
  have ha := (amplitude_bounds s).2
  have hn := amplitude_pos s
  have h₁ := mul_le_mul_of_nonneg_right ha (Wave.err_nn B u)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn.le ha 2) (modulus_nn u s)
  rw [smaller,expected,←vector_scale u.focus_fit,←vector_sub (shrink_fit s u)
      (show Fit 1 (amplitude B n • u.focus) from u.focus_fit.scale _),
    vector_mass (fit_sub (shrink_fit s u) (show Fit 1 (amplitude B n • u.focus) from u.focus_fit.scale _))]
  have hx : mid n*modulus B u = 16*(mid n*Wave.err 1 u)+16512*B := by
    rw [modulus,scaled_width]
    field_simp;ring
  rw [←hx]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left hv hp.le]

end
end XorOpenProblems.Transition
