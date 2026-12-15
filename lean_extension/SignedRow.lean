module

public import SignedForm

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The changes on nested rows of a signed eigenfunction are orthogonal
for the deletion form. Passing to absolute values makes the cross terms
nonpositive. This saves a separate minimizing extension. -/
variable {n : ℕ} {t s lam : ℝ} {f : CSimplex (n+2)}

def layer (f : CSimplex (n+2)) (t : ℝ) := row (extSimplex f) t

lemma on_layer (f : CSimplex (n+2)) (t : ℝ) (x : Vec (n+1)) :
    layer f t x = extSimplex f ((Fin.last (n+1)).insertNth t x) := rfl

lemma layer_fit (f : CSimplex (n+2)) (t : ℝ) :
    Fit (1-t) (layer f t) := (ext_fit f).row t

lemma layer_unit (f : CSimplex (n+2)) (t : ℝ) :
    Fit 1 (layer f t) := (ext_fit f).row_unit t

structure Above (lam : ℝ) (f : CSimplex (n+2)) : Prop where
  unit : ‖toL2 f‖=1
  eigen : A_u (units (n+2)) (toL2 f) = lam • toL2 f
  strict : Mk_val (n+1) < lam

lemma Above.pos (hf : Above lam f) : 0 < lam := (Mk_val_nonneg _).trans_lt hf.strict

lemma Above.layer_eq (hf : Above lam f) (ht : 0 ≤ t) (x : Vec (n+1))
    (hx : x ∈ scaledSimplex (n+1) (1-t)) :
    D lam (layer f t) x = marginal (extSimplex f) x := by
  let i := Fin.last (n+1)
  have hx' : x ∈ simplex (n+1) := ⟨hx.1,hx.2.trans (sub_le_self _ ht)⟩
  have hp : i.insertNth t x ∈ simplex (n+2) :=
    (mem_simplex_insertNth i t x).mpr ⟨hx',ht,by linarith [hx.2]⟩
  let y : simplex (n+2) := ⟨_,hp⟩
  have he : A_u_C (units (n+2)) f = lam • f := by
    apply toL2_injective
    rw [toL2_A_u_C,hf.eigen,map_smul]
  have hu := DFunLike.congr_fun he y
  rw [units_apply,Fin.sum_univ_succAbove _ i] at hu
  have hc (j) : A_C_op (i.succAbove j) f y = line j (layer f t) x := by
    rw [line_formula]
    exact (line_insert (F:=extSimplex f) (i:=i) j t x).symm
  have hm : A_C_op i f y = marginal (extSimplex f) x := by
    rw [line_formula]
    exact line_last _ _ _
  simp_rw [hc,hm] at hu
  rw [D,on_layer,extSimplex_of_mem _ hp,sub_eq_iff_eq_add]
  exact hu.symm

lemma Above.layer_zero (hf : Above lam f) :
    E lam (layer f 0) (layer f 0) = lam := by
  have hr : layer f 0 = extSimplex (section0 f) := (funext (ext_section f)).symm
  have h : E lam (layer f 0) (layer f 0) =
      Relative.dot (layer f 0) (marginal (extSimplex f)) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : layer f 0 x = 0
    · simp [hx]
    rw [hf.layer_eq le_rfl x ((layer_fit f 0).supp x hx)]
  have hv : marginal (extSimplex f) = extSimplex (integrated f) := by
    rw [ext_integrated]
    funext y
    simp only [marginal,row,slice,T_op,onSimplex_extSimplex]
  rw [h,hr,hv,Relative.dot,←inner_ext,inner_section,trace_pair _ f hf.eigen,
    hf.unit,one_pow,mul_one]

lemma Above.layer_change (hf : Above lam f) (hs : 0 ≤ s) (ht : s ≤ t)
    (x : Vec (n+1)) (hx : x ∈ scaledSimplex (n+1) (1-t)) :
    D lam (layer f s-layer f t) x = 0 := by
  rw [D_sub _ (layer_unit _ _) (layer_unit _ _),
    hf.layer_eq hs x ⟨hx.1,hx.2.trans (sub_le_sub_left ht 1)⟩,
    hf.layer_eq (hs.trans ht) x hx, sub_self]

lemma Above.energy_change (hf : Above lam f) (hs : 0 ≤ s) (ht : s ≤ t) :
    E lam (layer f s-layer f t) (layer f s-layer f t) =
      E lam (layer f s) (layer f s)-E lam (layer f t) (layer f t) := by
  let a := layer f s
  let b := layer f t
  have ha := layer_unit f s
  have hb := layer_unit f t
  have h : E lam b a = E lam b b := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : b x = 0
    · simp [hx]
    have hd := hf.layer_change hs ht x ((layer_fit _ _).supp x hx)
    rw [D_sub _ ha hb] at hd
    exact congrArg (b x * ·) (sub_eq_zero.mp hd)
  have hx : a-b = a+(-1:ℝ) • b := by simp [sub_eq_add_neg]
  change E lam (a-b) (a-b) = E lam a a-E lam b b
  rw [hx,E_add_scaled lam ha hb]
  change E lam (layer f t) (layer f s) = _ at h
  linarith only [h]

lemma Above.change_nonpos (hf : Above lam f) (hs : 0 ≤ s) (ht : s ≤ t)
    {v : Vec (n+1) → ℝ} (hv : Fit (1-t) v) (hp : ∀ x,0 ≤ v x) :
    E lam v (fun x => |(layer f s-layer f t) x|) ≤ 0 := by
  refine integral_nonpos (fun x => ?_)
  by_cases hx : v x = 0
  · simp [hx]
  refine mul_nonpos_of_nonneg_of_nonpos (hp x) ?_
  have h := hf.layer_change hs ht x (hv.supp x hx)
  unfold D at *
  have he := congrArg abs (sub_eq_zero.mp h)
  rw [abs_mul,abs_of_pos hf.pos] at he
  exact sub_nonpos.mpr (he.le.trans (abs_op (fit_sub (layer_unit f s) (layer_unit f t)) x))

lemma Above.energy_le (hf : Above lam f) (ht : 0 ≤ t) :
    E lam (layer f t) (layer f t) ≤ lam := by
  have hp := E_lower hf.strict.le (by norm_num : (0:ℝ)<1)
    (fit_sub (layer_fit f 0) ((layer_fit f t).widen (sub_le_sub_left ht 1)))
  rw [hf.energy_change le_rfl ht,hf.layer_zero,mul_zero,zero_mul] at hp
  exact sub_nonneg.mp hp

end
end XorOpenProblems.Signed
