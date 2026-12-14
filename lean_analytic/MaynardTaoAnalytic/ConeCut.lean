module

public import MaynardTaoAnalytic.KernelPartition

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Embed all interval, triangle, and tetrahedron integrals in the
unit cube with the simplex cutoff. -/
open Set
def cubed (f : Ternary) :=
  ∫ x in Icc (0:ℝ) 1,∫ y in Icc (0:ℝ) 1,∫ z in Icc (0:ℝ) 1,f x y z

lemma keep_self (f : Unary) {R : ℝ} (h : R ≤ 1) (hz : ∀ t,R < t → f t=0) :
    (∫ x in Icc (0:ℝ) 1,f x) = ∫ x in Icc 0 R,f x := by
  rw [← cut_upper f h]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by
    split
    · rfl
    next ht => exact hz t (lt_of_not_ge ht)

lemma embed_wedge (f : Binary) {R : ℝ} (h : R ≤ 1) : wedge R f =
    ∫ x in Icc (0:ℝ) 1,∫ y in Icc (0:ℝ) 1,if x+y ≤ R then f x y else 0 := by
  symm
  refine Eq.trans (b:=∫ x in Icc (0:ℝ) 1,∫ y in Icc 0 (R-x),f x y) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [add_comm x _,← le_sub_iff_add_le]
    exact cut_upper (f x) ((sub_le_self R hx.1).trans h)
  refine keep_self _ h ?_
  intro x hx;simp [Icc_eq_empty_of_lt (sub_neg.mpr hx)]

lemma embed_cone (f : Ternary) {R : ℝ} (h : R ≤ 1) :
    cone R f = cubed (fun x y z => if x+y+z ≤ R then f x y z else 0) := by
  symm
  refine Eq.trans (b:=∫ x in Icc (0:ℝ) 1,wedge (R-x) (f x)) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [embed_wedge _ ((sub_le_self R hx.1).trans h)]
    simp only [le_sub_iff_add_le]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ =>
      setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    rw [show y+z+x=x+y+z by ring]
  exact keep_self _ h fun x hx => wedge_empty _ (sub_nonpos.mpr hx.le)

def cut (r : ℝ) (f : Ternary) (x y z : ℝ) :=
  if x+y+z ≤ r then f x y z else 0

lemma cone_cut (f : Ternary) {R r : ℝ} (hr : r ≤ R) (h : R ≤ 1) :
    cone R (cut r f) = cone r f := by
  rw [embed_cone _ h,embed_cone f (hr.trans h)]
  congr 1
  funext x y z
  by_cases hx : x+y+z ≤ r
  · simp [cut,hx,hx.trans hr]
  simp [cut,hx]

lemma cone_cut_mul (f g : Ternary) {r : ℝ} (h : r ≤ 1) :
    cone 1 (fun x y z => cut r f x y z*g x y z) =
      cone r (fun x y z => f x y z*g x y z) := by
  rw [← cone_cut _ h le_rfl]
  exact cone_congr fun _ _ _ _ _ _ _ => by unfold cut;split <;> simp

lemma cone_cut_pair (f g : Ternary) {s t : ℝ} (hs : s ≤ 1) (h : s ≤ t) :
    cone 1 (fun x y z => cut s f x y z*cut t g x y z) =
      cone s (fun x y z => f x y z*g x y z) := by
  rw [cone_cut_mul _ _ hs]
  exact cone_congr fun _ _ _ _ _ _ hx => by rw [cut,ite_eq_left (hx.trans h)]

end
end MaynardTaoAnalytic.Quartic

