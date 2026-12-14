module

public import MaynardTaoAnalytic.GramCalculation

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The five-function Gram calculation, entry by entry. -/
open Set Finset Certificate Angular Relative

lemma cone_three {f g h : Ternary} (hf : R3 f) (hg : R3 g) (hh : R3 h) (R : ℝ) :
    cone R (fun x y z => f x y z+g x y z+h x y z) = cone R f+cone R g+cone R h := by
  have ha : R3 (fun x y z => f x y z+g x y z) :=
    fun hx hy hz => (hf hx hy hz).add (hg hx hy hz)
  rw [cone_add ha hh,cone_add hf hg]

namespace Gram

lemma reflected_val (v : Z.Poly) (x : ℝ) : Z.val x (reflected v) = Z.val (1-x) v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [reflected,Z.val_add,Z.val,Z.val_scale,ih,Z.val];push_cast;ring

lemma shift_val (b : Bool) (x : ℝ) : (shift b).ev x = 1-radius b x := by
  cases b <;> simp [shift,radius]

lemma radius_val (b : Bool) (p : RP) (x : ℝ) :
    (atRadius b p).ev x = p.ev (radius b x) := by
  cases b
  · simp [atRadius,radius]
  simp only [atRadius,reverse,RP.ev,RP.den,reflected_val,radius,↓reduceIte]

def term (p : Family) (s : ℝ) (i : ℕ) (x y z : ℝ) :=
  ((p.a i).ev s+(1-x-y-z)*(p.b i).ev s)*S i x y z

def vector (p : Family) (s x y z : ℝ) := ∑ i ∈ range 3,term p s i x y z

lemma reg_term (p : Family) (s : ℝ) (i : ℕ) : R3 (term p s i) :=
  fun hx hy hz => ((BFn.const _).add
    (((((BFn.const _).sub hx).sub hy).sub hz).mul (BFn.const _))).mul (reg_S i hx hy hz)

lemma reg_vector (p : Family) (s : ℝ) : R3 (vector p s) := by
  intro α _ x y z hx hy hz
  exact bSum (f:=fun i a => term p s i (x a) (y a) (z a)) _ fun i => reg_term p s i hx hy hz

def combination (R : ℝ) (i j k : ℕ) (c : ℝ) (x y z : ℝ) :=
  c*((R-x-y-z)^k*S i x y z*S j x y z)

lemma reg_combination (R : ℝ) (i j k : ℕ) (c : ℝ) : R3 (combination R i j k c) :=
  fun hx hy hz => (BFn.const _).mul
    (((bPow ((((BFn.const _).sub hx).sub hy).sub hz) _).mul (reg_S i hx hy hz)).mul
      (reg_S j hx hy hz))

lemma combination_val (R : ℝ) (i j k : ℕ) (c : ℝ) :
    cone R (combination R i j k c) = c * moment R i j k :=
  cone_scale _ _ _

lemma term_integral (R s t : ℝ) (i j : ℕ) (p q : Family) :
    let a := (p.a i).ev s
    let b := (p.b i).ev s
    let c := (q.a j).ev t
    let d := (q.b j).ev t
    cone R (fun x y z => term p s i x y z * term q t j x y z) =
      ((a+(1-R)*b)*(c+(1-R)*d))*moment R i j 0 +
      (a*d+b*c+2*(1-R)*b*d)*moment R i j 1 + b*d*moment R i j 2 := by
  intro a b c d
  rw [← combination_val,← combination_val,← combination_val,
    ← cone_three (reg_combination _ _ _ _ _) (reg_combination _ _ _ _ _) (reg_combination _ _ _ _ _)]
  apply cone_congr
  intro x y z _ _ _ _
  unfold combination a b c d term;ring

theorem part_eval (u : Bool) (p q : Family) {i j : ℕ} (hi : i < 3) (hj : j < 3)
    (s t : ℝ) (hr : 0 ≤ radius u s) :
    (part u p q i j).ev s t =
      cone (radius u s) (fun x y z => term p s i x y z * term q t j x y z) := by
  have hi' : i ≤ 2 := by omega
  have hj' : j ≤ 2 := by omega
  rw [term_integral]
  simp only [part,Bi.eval_add,Bi.eval_sep,RP.ev_add,RP.ev_mul,RP.ev_pow,
    radius_val,shift_val,entry_val hr hi' hj' (by decide : 0 ≤ 2),
    entry_val hr hi' hj' (by decide : 1 ≤ 2),entry_val hr hi' hj' (by decide : 2 ≤ 2)]
  rw [RP.ev_nat]
  push_cast;ring

end Gram

end
end MaynardTaoAnalytic.Quartic

