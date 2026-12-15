module

public import BridgeSpectrum
public import MaynardTaoAnalytic.SectorCross

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Raw sections at the fixed coordinate. All inequalities in this file
are exact, including on the closed simplex. -/
variable {n : ℕ} {R S lam : ℝ} {F G : Vec n → ℝ}

lemma fit_add (hf : Fit R F) (hg : Fit R G) : Fit R (F+G) := by
  refine ⟨hf.toBFn.add hg.toBFn,fun x h => ?_⟩
  by_contra hx
  exact h (by simp [not_ne_iff.mp (mt (hf.supp x) hx),not_ne_iff.mp (mt (hg.supp x) hx)])

lemma fit_sub (hf : Fit R F) (hg : Fit R G) : Fit R (F-G) := by
  refine ⟨hf.toBFn.sub hg.toBFn,fun x h => ?_⟩
  by_contra hx
  exact h (by simp [not_ne_iff.mp (mt (hf.supp x) hx),not_ne_iff.mp (mt (hg.supp x) hx)])

lemma fit_abs (hf : Fit R F) : Fit R (fun y => |F y|) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  exact ⟨⟨(by have := hf.meas;fun_prop),C,hC,fun x => by rw [abs_abs];apply h⟩,
    fun x hx => hf.supp x (abs_ne_zero.mp hx)⟩

def op (F : Vec n → ℝ) (x : Vec n) := ∑ i,line i F x

def D (lam : ℝ) (F : Vec n → ℝ) (x : Vec n) := lam*F x-op F x

def E (lam : ℝ) (F G : Vec n → ℝ) := ∫ x,F x*D lam G x

lemma op_bdd (hf : Fit R F) : BFn (op F) := by
  have hb (s : Finset (Fin n)) : BFn (fun x => ∑ i ∈ s,line i F x) := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using (BFn.const (α:=Vec n) 0)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf.line_bdd i).add ih
  exact hb Finset.univ

lemma E_int (lam : ℝ) (hf : Fit R F) (hg : Fit S G) :
    Integrable (fun x => F x*D lam G x) :=
  hf.prod (((BFn.const lam).mul hg.toBFn).sub (op_bdd hg))

lemma D_sub (lam : ℝ) (hf : Fit R F) (hg : Fit R G) (x : Vec n) :
    D lam (F-G) x = D lam F x-D lam G x := by
  have he (i : Fin n) : line i (F-G) x = line i F x-line i G x := by
    rw [(fit_sub hf hg).line_eq,hf.line_eq,hg.line_eq]
    exact integral_sub (hf.toBFn.interval (v:=Function.update x i) (by fun_prop))
      (hg.toBFn.interval (v:=Function.update x i) (by fun_prop))
  simp only [D,op,he,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

lemma abs_op (hf : Fit R F) (x : Vec n) :
    |op F x| ≤ op (fun x => |F x|) x := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hf.line_eq,(fit_abs hf).line_eq]
  exact abs_integral_le_integral_abs

lemma E_formula {F G : Vec (n+1) → ℝ} (lam : ℝ) (hf : Fit R F) (hg : Fit S G) :
    E lam F G = lam*Relative.dot F G - Empirical.form F G := by
  have h0 : Integrable (fun x => lam*(F x*G x)) := (hf.prod hg.toBFn).const_mul _
  have h1 := hf.prod (op_bdd hg)
  rw [E,Relative.dot,← integral_const_mul]
  have hh : Empirical.form F G = ∫ x,F x*op G x := by
    simp only [Empirical.form,op,Finset.mul_sum]
    exact (integral_finsetSum _ (fun i _ => hf.prod (hg.line_bdd i))).symm
  rw [hh,←integral_sub h0 h1]
  apply integral_congr_ae
  filter_upwards with x
  unfold D
  ring

lemma E_sym {f g : Vec (n+1) → ℝ} (lam : ℝ) (hf : Fit 1 f) (hg : Fit 1 g) :
    E lam f g = E lam g f := by
  rw [E_formula lam hf hg,E_formula lam hg hf,Relative.dot_comm,hf.trial.form_symm hg.trial]

lemma E_lower {f : Vec (n+1) → ℝ} (h : Mk_val (n+1) ≤ lam)
    {t : ℝ} (ht : t < 1) (hf : Fit (1-t) f) :
    Mk_val (n+1)*t*mass f ≤ E lam f f := by
  rw [E_formula lam hf hf,dot_self]
  have he : Empirical.form f f = qForm (units (n+1)) f := by
    simp only [Empirical.form,qForm,units,one_mul,energy]
  rw [he]
  have hh : qForm (units (n+1)) f ≤ (1-t)*Mk_val (n+1)*mass f :=
    qForm_bound hf (sub_pos.mpr ht) _
  linarith only [hh,mul_le_mul_of_nonneg_right h (mass_pos f)]

lemma E_abs (lam : ℝ) (hf : Fit R F) :
    E lam (fun x => |F x|) (fun x => |F x|) ≤ E lam F F := by
  apply integral_mono (E_int lam (fit_abs hf) (fit_abs hf)) (E_int lam hf hf)
  intro x
  have h : F x*op F x ≤ |F x| * op (fun y => |F y|) x := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_op hf x) (abs_nonneg (F x)))
  simp only [D]
  linarith only [h,congrArg (lam * ·) (sq_abs (F x))]

lemma E_add_scaled {f g : Vec (n+1) → ℝ} (lam : ℝ) (hf : Fit 1 f) (hg : Fit 1 g) (r : ℝ) :
    E lam (f+r • g) (f+r • g) = E lam f f+2*r*E lam g f+r^2*E lam g g := by
  have hu : Fit 1 (f+r • g) := fit_add hf (hg.scale r)
  have add (a b c : Vec (n+1) → ℝ) (ha : Fit 1 a) (hb : Fit 1 b) (hc : Fit 1 c) :
      E lam (a+r • b) c = E lam a c+r*E lam b c := by
    rw [E,E,E,← integral_const_mul,←integral_add (E_int lam ha hc) ((E_int lam hb hc).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [add _ _ _ hf hg hu,E_sym lam hf hu,E_sym lam hg hu,add _ _ _ hf hg hf,add _ _ _ hf hg hg,
      E_sym lam hf hg]
  ring

end
end XorOpenProblems.Signed
