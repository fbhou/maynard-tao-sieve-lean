module

public import KyDiagonal
public import MaynardTaoAnalytic.CellPenalty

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

/-! Actual normalized real eigenfunctions above the preceding norm.
No assumption on the sign or lower bound on the gap is used. -/

structure Wave (n : ℕ) where
  lam : ℝ
  f : CSimplex (n+3)
  above : Above lam f

variable {n : ℕ}

namespace Wave

def raw (u : Wave n) := extSimplex u.f
def vec (u : Wave n) := toL2 u.f
def lost (u : Wave n) := mid n-u.lam
def focus (u : Wave n) := fun y => (dim n/√(freq n))*marginal u.raw y

lemma good (u : Wave n) : Fit 1 u.raw := ext_fit u.f
lemma unit (u : Wave n) : ‖u.vec‖=1 := u.above.unit
lemma norm (u : Wave n) : mass u.raw = 1 := u.above.mass
lemma sym (u : Wave n) : Sym u.raw := u.above.sym.sym
lemma eig (u : Wave n) : A_u (units _) u.vec = u.lam • u.vec := u.above.eigen

lemma upper (u : Wave n) : u.lam ≤ mid n := by
  have h := inner_A_u_le_M_var (units _) u.vec
  rw [u.eig,real_inner_smul_right,real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one,mul_one] at h
  exact h

lemma loss_bound (u : Wave n) : 0 ≤ u.lost ∧ u.lost ≤ 1/dim n := by
  refine ⟨sub_nonneg.mpr u.upper,?_⟩
  exact (sub_le_sub le_rfl u.above.strict.le).trans (Mk_val_increment_le_inv (n+2))

lemma raw_inner (u v : Wave n) : dot u.raw v.raw = ⟪u.vec,v.vec⟫ :=
  (inner_ext u.f v.f).symm

lemma integral_eq (u : Wave n) : marginal u.raw = extSimplex (integrated u.f) := by
  rw [ext_integrated]
  funext y
  simp only [marginal,raw,row,slice,T_op,onSimplex_extSimplex]

lemma marginal_pair (u v : Wave n) :
    dim n * dot (marginal u.raw) (marginal v.raw) = u.lam * ⟪u.vec,v.vec⟫ := by
  have h := Low.sum_line_pair
    (eigenspace_above_Mk_prev_symmetric u.above.strict u.above.eigen)
    (eigenspace_above_Mk_prev_symmetric v.above.strict v.above.eigen)
  rw [u.above.eigen,real_inner_smul_left,← inner_integrated] at h
  rw [u.integral_eq,v.integral_eq,dot,←inner_ext]
  exact h.symm

lemma focus_fit (u : Wave n) : Fit 1 u.focus := u.good.marg.scale _

lemma focus_pair (u v : Wave n) :
    dot u.focus v.focus = u.lam/mid n * ⟪u.vec,v.vec⟫ := by
  have hn := dim_pos n
  have ht := mid_pos n
  have hb := freq_pos n
  unfold focus
  rw [dot_scale,dot_comm,dot_scale,dot_comm,←mul_assoc,←sq,div_pow,sq_sqrt hb.le]
  rw [freq]
  have h := u.marginal_pair v
  field_simp
  linarith only [h]

lemma focus_mass (u : Wave n) : mass u.focus = u.lam/mid n := by
  rw [←dot_self,u.focus_pair,real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one]

lemma focus_le (u : Wave n) : mass u.focus ≤ 1 := by
  rw [u.focus_mass]
  exact (div_le_one (mid_pos _)).mpr u.upper

lemma power (u : Wave n) : (∑ i,energy i u.raw) = u.lam := by
  have h := Marked.raw_form u.good.trial (units (n+3))
  have he : u.good.trial.lift = u.vec := ext_lift u.f
  rw [he,u.eig,real_inner_smul_right,real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one] at h
  simpa only [qForm,units,one_mul] using h

lemma loss_zero (u : ∀ n,Wave n) : Tendsto (fun n => (u n).lost) atTop (𝓝 0) :=
  squeeze_zero (fun n => (u n).loss_bound.1) (fun n => (u n).loss_bound.2)
    (tendsto_const_nhds.div_atTop dim_top)

lemma quotient_one (u : ∀ n,Wave n) :
    Tendsto (fun n => (u n).lam/mid n) atTop (𝓝 1) := by
  have h := ((loss_zero u).div_atTop mid_top).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have hn := mid_pos n
  unfold lost;field_simp;ring

end Wave

end
end XorOpenProblems.Ky
