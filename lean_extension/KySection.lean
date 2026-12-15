module

public import KyFocus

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

/-! The rescaled sections on the unit simplex. The extension in t
keeps bounded joint representatives everywhere. -/
variable {n : ℕ} {B x t : ℝ}

def radial (t : ℝ) := max (1-t) (1/2)
def pull (u : Wave n) : Sheet (n+2) := fun t => rescaled (radial t) (row u.raw t)
def offProfile (u : Wave n) : Sheet (n+2) := fun t => pull u t-u.target t

lemma radial_eq (s : Large B n) (ht : t ∈ Icc 0 (width B n)) :
    radial t = 1-t :=
  max_eq_left (by linarith only [ht.2,s.short])

lemma pull_at (s : Large B n) (u : Wave n) (ht : t ∈ Icc 0 (width B n)) :
    pull u t = rescaled (1-t) (row u.raw t) := by
  rw [pull,radial_eq s ht]

lemma pull_plane (u : Wave n) : Plane 1 (pull u) := by
  refine ⟨u.good.toBFn.rows (t:=fun p : ℝ × Vec (n+2) => p.1)
    (x:=fun p => radial p.1 • p.2) measurable_fst (by unfold radial;fun_prop),fun t => ?_⟩
  have hp : 0 < radial t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right _ _)
  exact (rescaled_fit (u.good.row t) hp).widen
    ((div_le_one hp).mpr (le_max_left _ _))

lemma off_plane (u : Wave n) : Plane 1 (offProfile u) :=
  (pull_plane u).sub u.target_ok

lemma off_point (u : Wave n) (s : Large B n) (ht : t ∈ Icc 0 (width B n)) :
    mass (offProfile u t) ≤ 4*mass (u.remnant t)+2*modulus B u*spike n t^2 := by
  have hh := mass_triangle (scaled_fit_two s ht (u.good.row_unit t))
    (scaled_fit_two s ht (u.target_ok.fit t))
    ((u.target_ok.fit t).widen (by norm_num : (1:ℝ) ≤ 2))
  have hl : mass (rescaled (1-t) (row u.raw t)-rescaled (1-t) (u.target t))
      ≤ 2*mass (u.remnant t) := scaled_two s ht (F:=u.remnant t)
  have hv : mass (rescaled (1-t) (u.target t)-u.target t) =
      spike n t^2*drift t u :=
    last_mass (rescaled (1-t) u.focus) u.focus (spike n t)
  rw [hv] at hh
  rw [offProfile,pull_at s u ht]
  linarith only [hh,hl,mul_le_mul_of_nonneg_left (drift_bound u s ht) (sq_nonneg (spike n t))]

def defect (B : ℝ) (u : Wave n) :=
  ∫ t in Icc 0 (width B n),mass (offProfile u t)

lemma defect_nn (B : ℝ) (u : Wave n) : 0 ≤ defect B u := integral_nonneg fun _ => mass_pos _

lemma defect_bound (u : Wave n) (s : Large B n) :
    defect B u ≤ 4*Wave.err B u + 2*modulus B u := by
  have hi := u.remnant_ok.sq_int 0 (width B n)
  have hj := (spike_bdd n).sq.intervalInt 0 (width B n)
  have hv : IntegrableOn (fun t => 4*mass (u.remnant t)+2*modulus B u*spike n t^2)
      (Icc 0 (width B n)) := (hi.integrable.const_mul _).add (hj.integrable.const_mul _)
  have h := setIntegral_mono_on ((off_plane u).sq_int _ _) hv measurableSet_Icc
    (fun _ ht => off_point u s ht)
  rw [integral_add (hi.integrable.const_mul _) (hj.integrable.const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact h.trans (add_le_add_right (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (modulus_nn u s)) (concentration_upper s)) _)

lemma defect_limit (hb : 1 ≤ B) (u : ∀ n,Wave n) :
    Tendsto (fun n => defect B (u n)) atTop (𝓝 0) := by
  have h := ((Wave.err_limit hb u).const_mul 4).add ((modulus_limit B u).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun n => defect_nn _ _)
    ((large_eventually hb).mono fun n hs => defect_bound _ hs) h

lemma row_mass (u : Wave n) (s : Large B n) :
    (∫ t in Icc 0 (width B n),mass (row u.raw t)) ≤ 1 := by
  have hh := u.good.mass_rows
  have hx : Icc 0 (width B n) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith only [s.short])
  exact (integral_mono_measure (Measure.restrict_mono hx le_rfl)
    (Eventually.of_forall fun _ => mass_pos _) ((Plane.rows u.good).sq_int 0 1).integrable).trans_eq
    (hh.symm.trans u.norm)

lemma pull_mass (u : Wave n) (s : Large B n) :
    (∫ t in Icc 0 (width B n),mass (pull u t)) ≤ 2 := by
  refine le_trans (b:=2*(∫ t in Icc 0 (width B n),mass (row u.raw t))) ?_
    (by linarith only [row_mass u s])
  rw [←integral_const_mul]
  refine setIntegral_mono_on ((pull_plane u).sq_int _ _)
    (((Plane.rows u.good).sq_int _ _).integrable.const_mul _) measurableSet_Icc ?_
  intro t ht
  rw [pull_at s u ht]
  exact scaled_two s ht

end
end XorOpenProblems.Ky
