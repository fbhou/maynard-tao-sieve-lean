module

public import KySection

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

/-! Contraction against the compactly supported window and its Gram
matrix to leading order. -/
variable {n j : ℕ} {B : ℝ}

def foldIn (B : ℝ) (n : ℕ) (u : Sheet j) :=
  average (fun t X => weight B n t*u t X) (width B n)

def shrink (B : ℝ) (u : Wave n) := foldIn B n (pull u)

lemma folded_fit {u : Sheet j} (s : Large B n) (hu : Plane 1 u) :
    Fit 1 (foldIn B n u) := (hu.mul (weight_bdd s)).avg _

lemma shrink_fit (s : Large B n) (u : Wave n) : Fit 1 (shrink B u) :=
  folded_fit s (pull_plane u)

lemma fold_bound {u : Sheet j} (s : Large B n) (hu : Plane 1 u) :
    mass (foldIn B n u) ≤ ∫ t in Icc 0 (width B n),mass (u t) := by
  rw [hu.swap_mass,mass]
  refine integral_mono (folded_fit s hu).square (hu.sq_prod _ _).integral_prod_right ?_
  intro X
  have hi := weight_bdd s
  have hj := hu.evaluate X
  let q := width B n
  have h := bochner_L2_cauchy_schwarz (u:=weight B n) (v:=fun t => u t X)
    (hi.sq.intervalInt 0 q) (hj.sq.intervalInt 0 q) ((hi.mul hj).intervalInt 0 q)
  have ha := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at ha
  exact ha.trans (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (weight_sq s))

lemma shrink_mass (s : Large B n) (u : Wave n) : mass (shrink B u) ≤ 2 :=
  (fold_bound s (pull_plane u)).trans (pull_mass u s)

def amplitude (B : ℝ) (n : ℕ) := ∫ t in Icc 0 (width B n),weight B n t*spike n t

lemma amplitude_bounds (s : Large B n) :
    (1-dim n*width B n)*overlap B ≤ amplitude B n ∧ amplitude B n ≤ overlap B := by
  have he : (∫ t in Icc 0 (width B n),win B n t*spike n t) = overlap B := by
    refine Eq.trans ?_ (win_overlap s)
    exact setIntegral_congr_fun measurableSet_Icc fun _ ht => by rw [spike_active _ ht.1]
  have hi := ((win_bdd B n).mul (spike_bdd n)).intervalInt 0 (width B n)
  have hj := ((weight_bdd s).mul (spike_bdd n)).intervalInt 0 (width B n)
  rw [amplitude,←he,←integral_const_mul]
  constructor
  · refine setIntegral_mono_on (hi.integrable.const_mul _) hj measurableSet_Icc ?_
    intro x hx
    rw [weight,mul_assoc]
    have h := shrink_power s hx (by omega : n+2≤n+3)
    exact mul_le_mul_of_nonneg_right (by linarith only [h])
      (mul_nonneg (win_limits _ _ _).1 (spike_pos _ _))
  exact setIntegral_mono_on hj hi measurableSet_Icc fun _ hx =>
    mul_le_mul_of_nonneg_right (weight_limits s hx).2 (spike_pos _ _)

lemma amplitude_limit (hb : 1 ≤ B) :
    Tendsto (amplitude B) atTop (𝓝 (overlap B)) := by
  have h := ((width_tiny B).const_sub 1).mul_const (overlap B)
  rw [sub_zero,one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((large_eventually hb).mono fun _ s => (amplitude_bounds s).1)
    ((large_eventually hb).mono fun _ s => (amplitude_bounds s).2)

lemma shrink_error (s : Large B n) (u : Wave n) :
    mass (shrink B u-amplitude B n • u.focus) ≤ defect B u := by
  have h : shrink B u-amplitude B n • u.focus = foldIn B n (offProfile u) := by
    ext X
    have hv := ((weight_bdd s).mul ((pull_plane u).evaluate X)).intervalInt 0 (width B n)
    have ht := (((weight_bdd s).mul (spike_bdd n)).intervalInt 0 (width B n)).integrable.mul_const
      (u.focus X)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,shrink,foldIn,average,offProfile,Wave.target,
      mul_sub,←mul_assoc (weight B n _) (spike n _),amplitude]
    rw [integral_sub hv ht,integral_mul_const]
  rw [h]
  exact fold_bound s (off_plane u)

end
end XorOpenProblems.Ky
