module

public import MaynardTaoAnalytic.SimplexBeta

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Change of order and basic estimates for integration on
a three-dimensional simplex. -/
open Set Relative
variable {f g : Ternary} {R : ℝ}

lemma cone_congr (h : ∀ x y z,0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z ≤ R → f x y z = g x y z) :
    cone R f = cone R g := by
  refine setIntegral_congr_fun measurableSet_Icc fun x hx =>
    wedge_congr fun y z hy hz hh => h x y z hx.1 hy hz ?_
  linarith

lemma cone_mono (hf : R3 f) (hg : R3 g)
    (h : ∀ x y z,0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z ≤ R → f x y z ≤ g x y z) :
    cone R f ≤ cone R g := by
  refine setIntegral_mono_on (hf.outInt R) (hg.outInt R) measurableSet_Icc fun x hx =>
    wedge_mono (hf.slice x) (hg.slice x) fun y z hy hz hh => h x y z hx.1 hy hz ?_
  linarith

lemma cone_scale (f : Ternary) (R c : ℝ) :
    cone R (fun x y z => c*f x y z) = c*cone R f := by
  simp only [cone,wedge,integral_const_mul]

lemma cone_right (f : Ternary) (R c : ℝ) :
    cone R (fun x y z => f x y z*c) = cone R f*c := by
  simp only [cone,wedge,integral_mul_const]

lemma cone_add (hf : R3 f) (hg : R3 g) (R : ℝ) :
    cone R (fun x y z => f x y z+g x y z) = cone R f+cone R g := by
  unfold cone
  rw [← integral_add (hf.outInt R) (hg.outInt R)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ => wedge_add (hf.slice x) (hg.slice x) _

lemma cone_sub (hf : R3 f) (hg : R3 g) (R : ℝ) :
    cone R (fun x y z => f x y z-g x y z) = cone R f-cone R g := by
  unfold cone
  rw [← integral_sub (hf.outInt R) (hg.outInt R)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ => wedge_sub (hf.slice x) (hg.slice x) _

@[simp] lemma cone_zero (R : ℝ) : cone R (fun _ _ _ => 0) = 0 := by simp [cone]

lemma cone_nonneg (h : ∀ x y z,0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z ≤ R → 0 ≤ f x y z) :
    0 ≤ cone R f := by
  refine setIntegral_nonneg measurableSet_Icc fun x hx =>
    wedge_nonneg fun y z hy hz hh => h x y z hx.1 hy hz ?_
  linarith

lemma cone_empty (f : Ternary) (h : R ≤ 0) : cone R f = 0 := by
  rcases h.eq_or_lt with rfl|h
  · simp [cone]
  simp [cone,Icc_eq_empty_of_lt h]

lemma cone_flip (hf : R3 f) (R : ℝ) :
    cone R f = cone R (fun x y z => f y x z) := by
  have hh := wedge_swap (f:=fun x y => ∫ z in Icc 0 (R-x-y),f x y z) (hf.moving R) R
  refine hh.trans ?_
  exact wedge_congr fun x y _ _ _ => by rw [sub_right_comm]

lemma cone_tail (hf : R3 f) (R : ℝ) :
    cone R f = cone R (fun x y z => f x z y) :=
  setIntegral_congr_fun measurableSet_Icc fun x _ => wedge_swap (hf.slice x) _

lemma cone_cycle (hf : R3 f) (R : ℝ) :
    cone R f = cone R (fun x y z => f y z x) :=
  (cone_tail hf R).trans (cone_flip (f:=fun x y z => f x z y)
    (fun hx hy hz => hf hx hz hy) R)

lemma wedge_const (hR : 0 ≤ R) (a : ℝ) : wedge R (fun _ _ => a) = a*R^2/2 := by
  have h := wedge_beta hR 0 0 0
  norm_num at h
  simpa using show wedge R (fun _ _ => a*1) = a*R^2/2 by
    rw [wedge_scale,h];ring

lemma cone_const (hR : 0 ≤ R) (a : ℝ) : cone R (fun _ _ _ => a) = a*R^3/6 := by
  have h := cone_beta hR 0 0 0 0
  norm_num at h
  simpa using show cone R (fun _ _ _ => a*1) = a*R^3/6 by
    rw [cone_scale,h];ring

end
end MaynardTaoAnalytic.Quartic

