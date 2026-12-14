module

public import MaynardTaoAnalytic.WeightedGround

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Scalar data of an eigenvector. We use the same homogeneous
normalization of J throughout, absorbing the squared coefficient B². -/
open Set Finset
variable {n : ℕ} {a : Fin n → ℝ} {F : Vec (n+1) → ℝ} {B T : ℝ}

def p (F : Vec (n+1) → ℝ) (t : ℝ) := mass (row F t)
def response (B : ℝ) (F : Vec (n+1) → ℝ) (t : ℝ) :=
  B * dot (row F t) (marginal F)
def corr (F : Vec (n+1) → ℝ) (t z : ℝ) := dot (row F t) (row F z)
def J (B : ℝ) (F : Vec (n+1) → ℝ) := B^2 * mass (marginal F)

lemma Fit.row_unit (hf : Fit 1 F) (t : ℝ) : Fit 1 (Relative.row F t) := by
  by_cases ht : 0 ≤ t
  · exact (hf.row t).widen (sub_le_self _ ht)
  rw [hf.row_off (show t ∉ Icc (0:ℝ) 1 from fun h => ht h.1)]
  exact ⟨BFn.const 0,fun x h => (h rfl).elim⟩

lemma Fit.corr_bdd (hf : Fit 1 F) : BFn (fun x : ℝ × ℝ => corr F x.1 x.2) := by
  have h := (hf.toBFn.rows (α:=(ℝ × ℝ) × Vec n) (measurable_fst.comp measurable_fst) measurable_snd).mul
    (hf.toBFn.rows (measurable_snd.comp measurable_fst) measurable_snd)
  have hh : (fun x : ℝ × ℝ => corr F x.1 x.2) = fun x =>
      ∫ y,Relative.row F x.1 y * Relative.row F x.2 y ∂μSimplex n := by
    ext x
    exact zero_extend_int (simplex_measurableSet _) (fun y hy => by
      rw [not_ne_iff.mp (mt ((hf.row_unit x.1).supp y) hy),zero_mul])
  rw [hh];exact h.integrate (μSimplex n)

lemma Fit.p_bdd (hf : Fit 1 F) : BFn (p F) := by
  have he : p F = fun x => corr F x x := by ext x;rw [corr,dot_self,p]
  rw [he];exact hf.corr_bdd.comp (u:=fun x => (x,x)) (by fun_prop)

lemma Fit.resp_bdd (hf : Fit 1 F) (B : ℝ) : BFn (response B F) :=
  (BFn.const B).mul (hf.dot_int hf.marg)

lemma Fit.corr_int (hf : Fit 1 F) (t B : ℝ) :
    B * (∫ z in Icc (0:ℝ) 1,corr F t z) = response B F t := by
  rw [response,dot_comm,hf.dot_marg (hf.row_unit t)]
  simp only [corr,dot_comm _ (Relative.row F t)]

lemma Fit.resp_int (hf : Fit 1 F) (B : ℝ) :
    B * (∫ z in Icc (0:ℝ) 1,response B F z) = J B F := by
  unfold J response
  rw [integral_const_mul,← hf.dot_marg hf.marg,dot_self];ring

lemma Model.p_int {u : Fin (n+1) → ℝ} (hf : Model u T F) :
    (∫ t in Icc (0:ℝ) 1,p F t) = 1 := hf.toFit.mass_rows.symm.trans hf.unit

lemma Model.corr_ge {u : Fin (n+1) → ℝ} (hf : Model u T F) {t z : ℝ}
    (ht : 0 ≤ t) (htz : t ≤ z) : p F z ≤ corr F t z := by
  rw [p,corr,dot_comm,dot,mass]
  refine integral_mono (hf.toFit.row_unit z).square
    ((hf.toFit.row_unit z).prod (hf.toFit.row_unit t).toBFn) (fun x => ?_)
  rw [sq]
  by_cases hz : row F z x = 0
  · simp [hz]
  have hx := (hf.toFit.row z).supp x hz
  rw [row_snoc,row_snoc]
  apply mul_le_mul_of_nonneg_left _ (hf.pos _)
  refine hf.dec _ _ (fun i => ?_) (fun i => ?_)
  · refine Fin.lastCases ?_ ?_ i
    · simpa using ht
    · intro j;simpa using hx.1 j
  · refine Fin.lastCases ?_ ?_ i
    · simpa using htz
    · intro j;simp

lemma Model.row_identity (hf : Model (Fin.snoc a B) T F) (t : ℝ) :
    qForm a (row F t) + response B F t = T * p F t := by
  have hi := hf.toFit.row_unit t
  unfold qForm energy response dot p mass
  simp_rw [← integral_const_mul]
  have hsum (i) (_ : i ∈ Finset.univ) :=
    (hi.prod (hi.line_bdd i)).const_mul (a i)
  rw [← integral_finsetSum _ hsum,← integral_add (integrable_finsetSum _ hsum)
    ((hi.prod hf.toFit.marg.toBFn).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hz : row F t x = 0
  · simp [hz]
  have h := hf.eig _ (hf.supp _ hz)
  rw [Fin.sum_univ_castSucc] at h
  have he (i : Fin n) : line i (row F t) x =
      line i.castSucc F ((Fin.last n).insertNth t x) := by
    rw [row,line_insert,Fin.succAbove_last]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,line_last,← he] at h
  change _ + B * marginal F x = T * row F t x at h
  have hh (i : Fin n) : a i * (row F t x * line i (row F t) x) =
      row F t x * (a i * line i (row F t) x) := by ring
  simp only [hh,← mul_sum]
  linear_combination row F t x * h

end
end MaynardTaoAnalytic.Relative

