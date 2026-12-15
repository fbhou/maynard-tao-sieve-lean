module

public import MeshAxes

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Polynomial antiderivatives for both moments of each subinterval. -/

def pol (a b c d t : ℝ) := 2*(a+b*t^2)*(c+d*t^3)

def ant0 (a b c d t : ℝ) :=
  2*(a*c*t+b*c*t^3/3+a*d*t^4/4+b*d*t^6/6)
def ant1 (a b c d t : ℝ) :=
  2*(a*c*t^2/2+b*c*t^4/4+a*d*t^5/5+b*d*t^7/7)

lemma deriv0 (a b c d t : ℝ) : HasDerivAt (ant0 a b c d) (pol a b c d t) t := by
  convert (((((hasDerivAt_id' t).const_mul (a*c)).add
    (((hasDerivAt_pow 3 t).const_mul (b*c)).div_const 3)).add
    (((hasDerivAt_pow 4 t).const_mul (a*d)).div_const 4)).add
    (((hasDerivAt_pow 6 t).const_mul (b*d)).div_const 6)).const_mul 2 using 1
  · rfl
  norm_num [pol]
  ring

lemma deriv1 (a b c d t : ℝ) : HasDerivAt (ant1 a b c d) (t*pol a b c d t) t := by
  convert ((((((hasDerivAt_pow 2 t).const_mul (a*c)).div_const 2).add
    (((hasDerivAt_pow 4 t).const_mul (b*c)).div_const 4)).add
    (((hasDerivAt_pow 5 t).const_mul (a*d)).div_const 5)).add
    (((hasDerivAt_pow 7 t).const_mul (b*d)).div_const 7)).const_mul 2 using 1
  · rfl
  norm_num [pol]
  ring

lemma endpoint0 (a b c d : ℤ) (i : ℕ) :
    ant0 a b c d (point i) = (primitive0 a b c d i:ℝ)/common := by
  unfold ant0 primitive0 common point
  push_cast
  have hd := D_pos
  field_simp
  ring

lemma endpoint1 (a b c d : ℤ) (i : ℕ) :
    ant1 a b c d (point i) = (primitive1 a b c d i:ℝ)/common := by
  unfold ant1 primitive1 common point
  push_cast
  have hd := D_pos
  field_simp
  ring

variable {i j k l a b : ℕ} {s : Tile}

lemma tile_value (hl : l ≤ 400) (hs : sGood k s=true) (hp : pGood l s=true) :
    EqOn (tent k l)
      (pol (constS k s.sl) (signS s.sl) (constP l s.pl) (signP l s.pl))
      (Icc (point s.lo) (point s.hi)) := by
  intro x hx
  rw [tent,pol,valS hs hx,valP hl hp hx]

lemma tile_mass (hl : l ≤ 400) (hs : sGood k s=true) (hp : pGood l s=true)
    (hv : s.lo ≤ s.hi) :
    (∫ t in Icc (point s.lo) (point s.hi),tent k l t) = (s.mom k l primitive0:ℝ)/common := by
  have h := point_le hv
  rw [setIntegral_congr_fun measurableSet_Icc (tile_value hl hs hp),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv0 _ _ _ _ x)
      (Continuous.intervalIntegrable (by unfold pol;fun_prop) _ _),endpoint0,endpoint0,
      ←sub_div,Tile.mom]
  push_cast
  rfl

lemma tile_first (hl : l ≤ 400) (hs : sGood k s=true) (hp : pGood l s=true)
    (hv : s.lo ≤ s.hi) :
    (∫ t in Icc (point s.lo) (point s.hi),t*tent k l t) = (s.mom k l primitive1:ℝ)/common := by
  have h := point_le hv
  have he : EqOn (fun t => t*tent k l t) (fun t =>
      t*pol (constS k s.sl) (signS s.sl) (constP l s.pl) (signP l s.pl) t)
      (Icc (point s.lo) (point s.hi)) := fun _ ht => congrArg _ (tile_value hl hs hp ht)
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv1 _ _ _ _ x)
      (Continuous.intervalIntegrable (by unfold pol;fun_prop) _ _),endpoint1,endpoint1,
      ←sub_div,Tile.mom]
  push_cast
  rfl

end
end XorOpenProblems.PriceTable
