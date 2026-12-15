module

public import DiagonalKernel

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A strictly positive main term, uniformly over all sufficiently thin slabs. -/

variable {n : ℕ} {a : ℝ} {p : ℝ → ℝ}

def halfMass (v : CSimplex n) :=
  ∫ y in scaledSimplex n (1/2), extSimplex v y^2

lemma halfMass_pos {v : CSimplex (n+1)} (hv : ∀ y, 0 < v y) : 0 < halfMass v := by
  have hi := (ext_fit v).square.integrableOn (s:=scaledSimplex (n+1) (1/2))
  rw [halfMass,integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi,
    Measure.restrict_apply' (scaledSimplex_measurableSet _ _)]
  have hs : scaledSimplex (n+1) (1/2) ⊆ Function.support (fun y => extSimplex v y^2) := by
    intro y hy
    have hm : y ∈ simplex (n+1) := scaled_le (n+1) (by norm_num : (1:ℝ)/2 ≤ 1) hy
    change extSimplex v y ^ 2 ≠ 0
    rw [extSimplex_of_mem _ hm]
    exact (sq_pos_of_pos (hv _)).ne'
  rw [inter_eq_self_of_subset_right hs]
  exact volume_scaledSimplex_pos (by norm_num)

lemma lift_coord (i : Fin (n+1)) (v : CSimplex n)
    (hp : Local a p) (ha : a ≤ 1/2) :
    halfMass v * bill a p ≤ coordMass (wave i v hp.toBFn) i := by
  let u := wave i v hp.toBFn
  let F := fun x : Vec (n+1) => x i*(atom i v p x)^2
  have hb := (atom_fit i v hp.toBFn).trial
  have hi : Integrable F volume := by
    refine hb.sq.mono' (((measurable_pi_apply i).mul (hb.meas.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖x i * (atom i v p x)^2‖ ≤ _
    by_cases hx : atom i v p x = 0
    · simp [hx]
    obtain ⟨h0,h1⟩ := simplex_subset_unitCube _ (hb.supp x hx) i trivial
    rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have he : coordMass u i = ∫ x,F x := by
    rw [coordMass, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=simplex (n+1))
      (f:=F) (fun x hx => by simp [F,not_ne_iff.mp (mt (hb.supp x) hx)])]
    exact integral_congr_ae ((EventuallyEq.rfl.mul ((wave_ae i v hp.toBFn).pow_const 2)))
  change _ ≤ coordMass u i
  rw [he,slice_integral i hi]
  have hh (t : ℝ) (y : Vec n) :
      F (i.insertNth t y) = t*p t^2 * row i v (t,y)^2 := by
    unfold F atom row
    simp only [Fin.insertNth_apply_same]
    ring
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (0:ℝ) a)
      (f:=fun t => ∫ y,F (i.insertNth t y)) (fun t ht => by simp [hh,hp.off ht])]
  rw [bill,←integral_const_mul]
  apply setIntegral_mono_on ((bill_int hp.toBFn a).const_mul _)
    (slice_integrable i hi).integral_prod_left.integrableOn measurableSet_Icc
  intro t ht
  simp_rw [hh,row_eval i v ht.1,integral_const_mul]
  have heq : (fun y => (scaledSimplex n (1-t)).indicator (extSimplex v) y ^2) =
      (scaledSimplex n (1-t)).indicator (fun y => (extSimplex v y)^2) := by
    ext y
    by_cases hy : y ∈ scaledSimplex n (1-t) <;> simp [hy]
  rw [heq,integral_indicator (scaledSimplex_measurableSet _ _),mul_comm (halfMass v)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht.1 (sq_nonneg _))
  exact setIntegral_mono_set (ext_fit v).square.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (scaled_le n (by linarith [ht.2] : (1:ℝ)/2 ≤ 1-t)))

def baseCost (v : CSimplex n) := Mk_val n * halfMass v

lemma lift_lower (i : Fin (n+2)) (v : CSimplex (n+1))
    (hp : Local a p) (h0 : MeanZero a p) (ha : 0 ≤ a) (ha' : a ≤ 1/4) :
    (baseCost v-4*diagCost v*a)*bill a p ≤
        form (n+1) (wave i v hp.toBFn) (wave i v hp.toBFn) := by
  let u := wave i v hp.toBFn
  have hs := omit_slice (n:=n+1) rfl (Mk_val (n+1)) i u
  rw [omitForm,inner_A_op_self] at hs
  have hw := (le_abs_self _).trans (edge_bound (gram_kernel i v ha') ha
    hp.toBFn hp.toBFn h0 h0)
  rw [← wave_diag i v hp] at hw
  have hm := mul_le_mul_of_nonneg_left (lift_coord i v hp (by linarith)) (Mk_val_nonneg (n+1))
  unfold baseCost form
  unfold u at hs
  linarith only [hs,hw,hm]

lemma wave_line_sq (i : Fin (n+1)) (v : CSimplex n)
    (hp : Local a p) (h0 : MeanZero a p) (ha : 0 ≤ a) (ha' : a ≤ 1/4) :
    ‖A_op i (wave i v hp.toBFn)‖^2 ≤ 4*diagCost v*a*bill a p := by
  refine (norm_A_op_sq_le_J_func _ _).trans ?_
  rw [wave_diag i v hp]
  exact (le_abs_self _).trans ((edge_bound (gram_kernel i v ha') ha hp.toBFn hp.toBFn
    h0 h0).trans_eq (by ring))

lemma line_outside (i : Fin (n+1)) (v : CSimplex n)
    (hp : Local a p) (h0 : MeanZero a p) (x : Vec (n+1))
    (hx : x ∈ simplex (n+1)) (hxa : a < x i) : A_raw i (atom i v p) x = 0 := by
  let y : Vec n := fun j => x (i.succAbove j)
  have hy : y ∈ simplex n := (eraseMap i ⟨x,hx⟩).2
  have hh : x i + ∑ j,y j ≤ 1 := by
    have h := hx.2
    rw [Fin.sum_univ_succAbove _ i] at h
    exact h
  rw [A_raw,T_op,(atom_fit i v hp.toBFn).trial.extended]
  change (∫ t, atom i v p (i.insertNth t y)) = 0
  refine Eq.trans (b:=(∫ t in Icc 0 a, p t*extSimplex v y)) ?_ ?_
  · rw [←integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [atom,Fin.insertNth_apply_same]
    by_cases ht : t ∈ Icc 0 a
    · have hm := (mem_simplex_insertNth i t y).mpr ⟨hy,ht.1,by linarith [ht.2]⟩
      rw [node_row i v _ hm,indicator_of_mem ht]
      simp only [Fin.insertNth_apply_succAbove]
    rw [hp.off ht,zero_mul,indicator_of_notMem ht]
  rw [integral_mul_const,show (∫ t in Icc 0 a,p t)=0 from h0,zero_mul]

lemma wave_band (i : Fin (n+1)) (v : CSimplex n) (hp : Local a p) :
    band i a (wave i v hp.toBFn) = wave i v hp.toBFn := by
  apply Lp.ext
  filter_upwards [band_ae i a (wave i v hp.toBFn),wave_ae i v hp.toBFn] with x hx hy
  rw [hx,hy,ShortFiber.cut,atom]
  by_cases h : x i ≤ a
  · rw [ite_eq_left h,one_mul]
  rw [hp.off (fun t => h t.2),zero_mul,mul_zero]

lemma line_band (i : Fin (n+1)) (v : CSimplex n) (hp : Local a p)
    (h0 : MeanZero a p) :
    band i a (A_op i (wave i v hp.toBFn)) = A_op i (wave i v hp.toBFn) := by
  apply Lp.ext
  have h := (A_op_ae_eq i (wave i v hp.toBFn)).trans
    (A_raw_ae_congr i (wave_ae i v hp.toBFn))
  filter_upwards [band_ae i a (A_op i (wave i v hp.toBFn)), h,
    ae_restrict_mem (simplex_measurableSet _)] with x hx hy hm
  rw [hx,hy,ShortFiber.cut]
  split
  · rw [one_mul]
  · rename_i hh
    rw [line_outside i v hp h0 x hm (lt_of_not_ge hh), mul_zero]

end
end XorOpenProblems.Count

