module

public import TailWeight
public import ShortBound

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

/-! Translate the tail of the marked variable without changing any
old variable. The new radius is exactly one minus the cut. -/
variable {n : ℕ} {B r R b : ℝ} {h : Vec (n+3) → ℝ} {F : Vec (n+4) → ℝ}

def later (b : ℝ) (F : Vec (n+4) → ℝ) :=
  stack (fun t X => if 0 ≤ t then row F (t+b) X else 0)

lemma later_fit (b : ℝ) (hf : Fit 1 F) : Fit (1-b) (later b F) := by
  apply stack_fit
  · have h := hf.toBFn.rows (x:=fun p : ℝ × Vec (n+3) => p.2)
      (t:=fun p => p.1+b) (by fun_prop) measurable_snd
    have hh := h.cut (s:={p | 0 ≤ p.1}) (measurableSet_le (g:=fun p : ℝ × Vec (n+3) => p.1)
      measurable_const measurable_fst)
    convert hh using 1
    ext p
    by_cases hp : 0 ≤ p.1 <;> simp [hp]
  intro t X hx
  split at hx
  next ht =>
    rw [show 1-b-t=1-(t+b) by ring]
    exact ⟨ht,(hf.row (t+b)).supp _ hx⟩
  exact (hx rfl).elim

lemma radius_rows (m : ℝ) (hh : Fit 1 h) (hf : Fit R F) :
    score m h F = ∫ t in Ioo (0:ℝ) R,valueAt m h (row F t) := by
  have hp := (hf.q_int (units (n+3))).integrableOn (s:=Icc (0:ℝ) R)
  have hq := (hf.mass_int.integrableOn (s:=Icc (0:ℝ) R)).integrable.const_mul m
  have hr := ((hf.dot_int hh).intervalInt 0 R).integrable.const_mul 2
  rw [score,hf.q_rows,hf.mass_rows,hf.dot_marg hh,zero_mul,add_zero,
    ←integral_const_mul,←integral_const_mul,←integral_sub hq hp,←integral_sub hr (hq.sub' hp),
    integral_Icc_eq_integral_Ioo]
  rfl

lemma translate_score (s : Large B n) (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) :
    score m h (later (Ky.width B n) F) = back B m h F := by
  let b := Ky.width B n
  have hb := (cut_spec s).2
  rw [radius_rows m hh (later_fit _ hf),
    setIntegral_congr_fun measurableSet_Ioo
      (g:=fun t => valueAt m h (row F (t+b))) (by
      intro t ht
      simp only [later,row_stack,ite_eq_left ht.1.le,b]),back,
    setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le (sub_nonneg.mpr hb),←intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_comp_add_right (fun x => valueAt m h (row F x)) b]
  simp [b]

lemma radius_price (hh : Perp h) (hf : Fit R F) (hR : 0 < R) (hR' : R ≤ 1)
    (hr : 0 < r) (hc : R*specified n r ≤ mid n) :
    score (mid n) h F ≤ 1/r := by
  have he : qForm (Fin.snoc (units (n+3)) r) F ≤ R*specified n r*mass F :=
    qForm_bound hf hR _
  have hm := Marked.dual_square (vector (marginal F)) (vector h) hr 1
  rw [vector_dot (hf.marg.widen hR') hh.fit,vector_mass (hf.marg.widen hR'),
    hh.norm] at hm
  rw [hf.q_rows,hf.energy_last] at he
  rw [score,hf.q_rows,one_div]
  linarith only [hm,he,mul_le_mul_of_nonneg_right hc (mass_pos F)]

lemma back_le (s : Large B n) (hh : Perp h) (hf : Fit 1 F) (hr : 0 < r)
    (hc : (1-Ky.width B n)*specified n r ≤ mid n) :
    back B (mid n) h F ≤ 1/r := by
  rw [←translate_score s _ hh.fit hf]
  exact radius_price hh (later_fit _ hf) (by linarith only [s.short])
    (sub_le_self _ s.pos.le) hr hc

end
end XorOpenProblems.Transition
