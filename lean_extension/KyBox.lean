module

public import KyEnergy

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two-variable expressions with the common deletion kernel. -/
variable {j n : ℕ} {B : ℝ}

def squareInt (q : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫ u in Icc 0 q,∫ v in Icc 0 q,F u v
def pair0 (u v : Wave n) (x y : ℝ) := dot (pull u y) (pull v x)
def pair1 (u v : Wave n) (x y : ℝ) := E (mid n) (pull u y) (pull v x)
def product (B : ℝ) (n : ℕ) (x y : ℝ) := weight B n x*weight B n y

lemma smaller_dot (s : Large B n) (u v : Wave n) :
    ⟪smaller B u,smaller B v⟫ =
      squareInt (width B n) (fun x y => product B n x y*pair0 u v x y) := by
  rw [smaller,smaller,vector_dot (shrink_fit s u) (shrink_fit s v),dot_comm]
  unfold shrink
  rw [dot_fold s (pull_plane v) (folded_fit s (pull_plane u)).toBFn,squareInt]
  apply integral_congr_ae
  filter_upwards with x
  rw [dot_comm,dot_fold s (pull_plane u) ((pull_plane v).fit x).toBFn,←integral_const_mul]
  simp only [product,pair0,mul_assoc]

lemma smaller_form (s : Large B n) (u v : Wave n) :
    formVal (mid n) (smaller B u) (smaller B v) =
      squareInt (width B n) (fun x y => product B n x y*pair1 u v x y) := by
  rw [smaller,smaller,vector_energy (shrink_fit s u) (shrink_fit s v),
    E_sym _ (shrink_fit s u) (shrink_fit s v)]
  unfold shrink
  rw [E_fold s (pull_plane v) (folded_fit s (pull_plane u)),squareInt]
  apply integral_congr_ae
  filter_upwards with x
  rw [E_sym _ ((pull_plane v).fit x) (folded_fit s (pull_plane u)),
    E_fold s (pull_plane u) ((pull_plane v).fit x),←integral_const_mul]
  simp only [product,pair1,mul_assoc]

lemma fee_int (s : Large B n) (u : Wave n) :
    (∫ t in Icc 0 (width B n),fee u t) ≤ (4*B+2)/dim n := by
  have hi := (fee_bdd u).intervalInt 0 (width B n)
  have hj := ((Plane.rows u.good).sq_int 0 (width B n)).integrable.const_mul (1/dim n)
  have hk := integrableOn_const (C:=mid n) (μ:=volume)
    (isCompact_Icc (a:=0) (b:=width B n)).measure_lt_top.ne
  have h : IntegrableOn (fun t => mid n+1/dim n*mass (row u.raw t)) (Icc 0 (width B n)) :=
    hk.integrable.add hj
  have ht := setIntegral_mono_on hi (h.integrable.const_mul 2) measurableSet_Icc
    (fun _ hx => fee_point s u hx)
  rw [integral_const_mul,integral_add hk hj,integral_const_mul,setIntegral_const,
    smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal s.pos.le] at ht
  have hd := dim_pos n
  have hv := width_mul n B
  unfold freq at hv
  apply (le_div_iff₀ hd).mpr
  have hq := mul_le_mul_of_nonneg_right ht hd.le
  field_simp at hq
  linarith only [hq,hv,row_mass u s]

lemma pair0_bfn (u v : Wave n) : BFn (fun p : ℝ × ℝ => pair0 u v p.1 p.2) :=
  ((pull_plane u).dot2 (pull_plane v)).comp (u:=Prod.swap) measurable_swap

lemma pair1_bfn (u v : Wave n) : BFn (fun p : ℝ × ℝ => pair1 u v p.1 p.2) :=
  ((pull_plane u).energy2 (pull_plane v) (mid n)).comp (u:=Prod.swap) measurable_swap

lemma product_bfn (s : Large B n) : BFn (fun p : ℝ × ℝ => product B n p.1 p.2) :=
  ((weight_bdd s).comp measurable_fst).mul ((weight_bdd s).comp measurable_snd)

end
end XorOpenProblems.Ky
