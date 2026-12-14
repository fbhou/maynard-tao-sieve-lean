module

public import MaynardTaoAnalytic.LiftLower

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating a sum of lifted rows costs at most a factor of
three in norm. This gives simultaneous bounds on the two parts of
the section flux. -/
open Set Relative

lemma turns_square {a : Ternary} (ha : R3 a) :
    square3 (turns a) ≤ 9*square3 a := by
  let b := fun x y z => a x y z^2
  have hb : R3 b := fun hx hy hz => (ha hx hy hz).sq
  have hc : R3 (fun x y z => turns a x y z^2) := fun hx hy hz => (turns_reg ha hx hy hz).sq
  have hd : R3 (fun x y z => 3*turns b x y z) :=
    fun hx hy hz => (BFn.const _).mul (turns_reg hb hx hy hz)
  refine (cone_mono (g:=fun x y z => 3*turns b x y z) hc hd (R:=1) ?_).trans_eq ?_
  · intro x y z _ _ _ _
    unfold b turns
    linarith only [sq_nonneg (a x y z-a y z x),sq_nonneg (a y z x-a z x y),sq_nonneg (a z x y-a x y z)]
  rw [cone_scale,cone_turns hb]
  unfold square3 b;ring

lemma row_square {a : Ternary} {f : Unary} {C : ℝ} (ha : R3 a) (hf : R1 f)
    (h : ∀ x ∈ Icc (0:ℝ) 1,wedge (1-x) (fun y z => a x y z^2) ≤ C*cost x) :
    square3 (turns (fun x y z => f x*a x y z)) ≤ 9*(C*work f) := by
  have hi : R3 (fun x y z => f x*a x y z) := fun hx hy hz => (hf hx).mul (ha hx hy hz)
  refine (turns_square hi).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hj : R3 (fun x y z => (f x*a x y z)^2) := fun hx hy hz => (hi hx hy hz).sq
  have hk : R1 (fun x => C*(tariff x*f x^2)) :=
    fun hx => (BFn.const _).mul ((R1.cont tariff_cont hx).mul (hf hx).sq)
  rw [work,← integral_const_mul]
  refine setIntegral_mono_on (hj.outInt 1) (hk.int 0 1) measurableSet_Icc fun x hx => ?_
  simp only [mul_pow]
  rw [wedge_scale,tariff_eq hx]
  exact (mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)).trans_eq (by ring)

def errorLift (q : Binary) (f : Unary) :=
  turns (fun x y z => f x*residual (Mk_val 3) q x y z)
def scaled (f : Unary) (t : ℝ) := Mk_val 3*t*f t

variable {q : Binary} {f : Unary}
lemma scaled_reg (hf : R1 f) : R1 (scaled f) :=
  fun ht => ((BFn.const _).mul ht).mul (hf ht)
lemma errorLift_reg (hq : R2 q) (hf : R1 f) : R3 (errorLift q f) := by
  have hr : R3 (fun x y z => f x*residual (Mk_val 3) q x y z) :=
    fun hx hy hz => (hf hx).mul (residual_reg hq _ hx hy hz)
  intro α _ x y z hx hy hz
  exact turns_reg (f:=fun x y z => f x*residual (Mk_val 3) q x y z) hr hx hy hz

theorem Profile.small_lift (hq : Profile q) (hf : R1 f) :
    length3 (errorLift q f) ≤ 78/1000 * length1 f := by
  apply len3_bound (mul_nonneg (by norm_num) (length1_nn _))
  rw [mul_pow,length1_sq]
  exact (row_square (a:=residual (Mk_val 3) q) (residual_reg hq.reg _) hf
    (C:=(26/1000)^2) (fun _ h => hq.residual_norm h)).trans_eq (by ring)

lemma flow_split (q : Binary) (f : Unary) :
    turns (flow q f) = liftSum q (scaled f) + errorLift q f := by
  funext x y z
  simp only [liftSum,errorLift,turns,flow,scaled,residual,liftRow,Pi.add_apply];ring

theorem Profile.large_lift (hq : Profile q) (hf : R1 f) :
    length3 (liftSum q (scaled f)) ≤ 15*length1 f := by
  let a := fun x y z => Mk_val 3*x*channel q x y z
  have ha : R3 a :=
    fun hx hy hz => ((BFn.const _).mul hx).mul (channel_reg hq.reg hx hy hz)
  have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      wedge (1-x) (fun y z => a x y z^2) ≤ 20*cost x := by
    have hg : (Mk_val 3)^2*x^2 ≤ 4*x := by
      have h₁ : (Mk_val 3)^2 ≤ 4 := by nlinarith [norm_safe.1,norm_safe.2]
      exact mul_le_mul h₁ (by nlinarith [hx.1,hx.2]) (sq_nonneg _) (by norm_num)
    simp only [a,mul_pow]
    rw [wedge_scale]
    have hn : 0 ≤ wedge (1-x) (fun y z => channel q x y z^2) :=
      wedge_nonneg fun _ _ _ _ _ => sq_nonneg _
    refine (mul_le_mul hg (hq.section_range hx).2 hn (by linarith [hx.1])).trans ?_
    linarith only [cost_lower hx]
  have he : liftSum q (scaled f) = turns (fun x y z => f x*a x y z) := by
    unfold liftSum;congr 1;funext x y z;unfold liftRow scaled a;ring
  rw [he]
  apply len3_bound (mul_nonneg (by norm_num) (length1_nn _))
  rw [mul_pow,length1_sq]
  exact (row_square ha hf hh).trans (by linarith only [work_nn f])

end
end MaynardTaoAnalytic.Quartic

