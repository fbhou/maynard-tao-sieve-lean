module

public import SignedPosition

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dilation of any set of coordinates by a common factor, including
the n−1 positions left after fixing one coordinate. -/
open Finset

variable {n : ℕ} {r R S : ℝ}

def move (s : Finset (Fin n)) (r : ℝ) (x : Vec n) : Vec n :=
  fun i => if i ∈ s then r*x i else x i

lemma move_insert (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (r : ℝ) :
    move (insert i s) r = (move s r) ∘ axis i r := by
  ext x j
  by_cases hj : j=i
  · subst j
    simp [axis,move,hi]
  simp [move,axis,hj]

lemma move_empty (r : ℝ) : move (n:=n) ∅ r = id := by ext; simp [move]

lemma move_fit {F : Vec n → ℝ} (s : Finset (Fin n)) (hr : 0 < r) (hu : r ≤ 1)
    (hf : Fit R F) : Fit (R/r^s.card) (F ∘ move s r) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.card_empty,pow_zero,div_one,move_empty,Function.comp_id] using hf
  | @insert i s hi ih =>
    rw [move_insert s i hi,card_insert_of_notMem hi,pow_succ,div_mul_eq_div_div]
    exact axis_fit i hr hu ih

lemma jump_triangle {F G H : Vec n → ℝ} {T : ℝ}
    (hf : Fit R F) (hg : Fit S G) (hh : Fit T H) :
    jump F H ≤ jump F G + jump G H := by
  rw [jump,jump,jump,← integral_add (jump_int hf hg) (jump_int hg hh)]
  exact integral_mono (jump_int hf hh) ((jump_int hf hg).add (jump_int hg hh)) fun x =>
    abs_sub_le _ _ _

variable {lam : ℝ} {f : CSimplex (n+2)}

theorem many_positions (hf : Above lam f) (s : Finset (Fin (n+2)))
    (hr : 1/2 ≤ r) (hr' : r < 1) :
    r^s.card*jump (extSimplex f ∘ move s r) (extSimplex f)
      ≤ 258*s.card*(1-r) := by
  have hp : 0 < r := by linarith
  induction s using Finset.induction with
  | empty => simp [move_empty,jump]
  | @insert i s hi ih =>
    let G := extSimplex f ∘ move s r
    let F := extSimplex f
    have hF := ext_fit f
    have hG := move_fit s hp hr'.le hF
    have ht := jump_triangle (axis_fit i hp hr'.le hG) (axis_fit i hp hr'.le hF) hF
    have he : r*jump (G ∘ axis i r) (F ∘ axis i r) = jump G F :=
      move_jump i hp hr'.le hG hF
    rw [move_insert s i hi,card_insert_of_notMem hi,pow_succ,Nat.cast_add,Nat.cast_one]
    change r^s.card*r*jump (G ∘ axis i r) F ≤ _
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r^s.card*r)).trans ?_
    rw [mul_add,mul_assoc,he]
    have h1 : r^s.card*r*jump (F ∘ axis i r) F ≤ 258*(1-r) :=
      (mul_le_mul_of_nonneg_left (one_position hf i hr hr')
        (by positivity : 0 ≤ r^s.card*r)).trans
        (mul_le_of_le_one_left (by linarith)
          (by rw [← pow_succ];exact pow_le_one₀ hp.le hr'.le))
    change r^s.card*jump G F ≤ _ at ih
    linarith only [ih,h1]

lemma square_J (x y : ℝ) : (x-y)^2 ≤ 2*|J x-J y| := by
  rcases le_total x y with h|h
  · have he := neg_le_abs (J x-J y)
    unfold J at he ⊢
    rcases le_total y 0 with hy|hy
    · rw [abs_of_nonpos hy,abs_of_nonpos (h.trans hy)] at he ⊢
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hy]
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx,abs_of_nonneg hy] at he ⊢
      nlinarith [sq_nonneg (x+y)]
    rw [abs_of_nonneg hx,abs_of_nonneg hy] at he ⊢
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  have he := le_abs_self (J x-J y)
  unfold J at he ⊢
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx,abs_of_nonpos (h.trans hx)] at he ⊢
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hx]
  rcases le_total y 0 with hy|hy
  · rw [abs_of_nonpos hy,abs_of_nonneg hx] at he ⊢
    nlinarith [sq_nonneg (x+y)]
  rw [abs_of_nonneg hx,abs_of_nonneg hy] at he ⊢
  nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]

theorem scaled_L2 (hf : Above lam f) (s : Finset (Fin (n+2))) (hr : 1/2 ≤ r) (hr' : r < 1) :
    r^s.card*mass (extSimplex f ∘ move s r-extSimplex f) ≤ 516*s.card*(1-r) := by
  have hp : 0 < r := by linarith
  let A := extSimplex f ∘ move s r
  let B := extSimplex f
  have ha := move_fit s hp hr'.le (ext_fit f)
  have hb : Fit (1/r^s.card) B :=
    (ext_fit f).widen ((one_le_div (by positivity)).mpr (pow_le_one₀ hp.le hr'.le))
  have h : mass (A-B) ≤ 2*jump A B := by
    rw [mass,jump,← integral_const_mul]
    exact integral_mono (fit_sub ha hb).square ((jump_int ha hb).const_mul _)
      fun x => square_J (A x) (B x)
  have hv : r^s.card*jump A B ≤ 258*s.card*(1-r) := many_positions hf s hr hr'
  change r^s.card*mass (A-B) ≤ _
  linarith only [hv,mul_le_mul_of_nonneg_left h (pow_nonneg hp.le s.card)]

end
end XorOpenProblems.Signed
