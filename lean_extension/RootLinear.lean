module

public import RootRow

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bilinear identities for finite profiles. These expansions allow
a negative coefficient even though the component trials have one sign. -/
variable {a R d : ℝ} {U V W : Profile}
open Finset

lemma prod_comm (U V : Profile) : prod U V = prod V U :=
  tsum_congr fun _ => Relative.dot_comm _ _

lemma prod_self (U : Profile) : prod U U = size U :=
  tsum_congr fun _ => dot_self _

lemma prod_along (hu : Sectors a R U) (hv : Sectors a R V) (hw : Sectors a R W)
    (d : ℝ) : prod (along d U V) W = d*prod U W + prod V W := by
  obtain ⟨m,hm⟩ := hu.limit
  rw [prod_comm,hw.prod_range hm,hu.prod_range hm,hv.prod_range hm,Finset.mul_sum,
    ←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Relative.dot_comm]
  unfold dot along
  simp only [add_mul,mul_assoc]
  rw [integral_add (((hu.level j).toFit.prod (hw.level j).toBFn).const_mul d)
    ((hv.level j).toFit.prod (hw.level j).toBFn),integral_const_mul]

lemma remove_along (hu : Sectors a R U) (hv : Sectors a R V) (d : ℝ) :
    remove (along d U V) = along d (remove U) (remove V) := by
  ext j X
  let f := U (j+1)
  let g := V (j+1)
  have h : marginal (along d U V (j+1)) X = d*marginal f X + marginal g X := by
    change (∫ x,d*row f x X+row g x X) = _
    rw [integral_add ((row_int (hu.level (j+1)).toFit X).const_mul d)
      (row_int (hv.level (j+1)).toFit X),integral_const_mul]
    rfl
  rw [remove,h,along,remove,remove]
  unfold f g
  ring

lemma prod_mul (d : ℝ) (U V : Profile) :
    prod (stretch d U) V = d*prod U V := by
  rw [prod,prod,←tsum_mul_left]
  exact tsum_congr fun _ => dot_scale _ _ _

lemma cross_bound (hu : Sectors a R U) (hv : Sectors a R V) :
    2*prod U V ≤ size U+size V := by
  have h := size_nn (along (-1) U V)
  rw [size_along hu hv] at h
  linarith only [h]

lemma mix_sum (hu : Sectors a R U) (hv : Sectors a R V) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) : Sectors a R (along d U (stretch e V)) :=
  hu.add (hv.mul he) hd

lemma mix_size (hu : Sectors a R U) (hv : Sectors a R V) (d : ℝ) {e : ℝ} (he : 0 ≤ e) :
    size (along d U (stretch e V)) = d^2*size U+2*d*e*prod U V+e^2*size V := by
  rw [size_along hu (hv.mul he),size_stretch,prod_comm U,prod_mul,prod_comm V];ring

lemma covariance (hu : Sectors a R U) (hy : Sectors a R V) (hs : size U = 1)
    {t A r : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ A) (hr : 0 ≤ r) :
    4*t*A*(prod V (remove U)-prod U (remove U)*prod V U) ≤
      A^2*(size V-2*r*prod V U+r^2)+4*t^2*spread U := by
  let p := prod U (remove U)
  have hp : 0 ≤ p := prod_nn hu hu.del
  have hd : 0 ≤ 2*t*p := by positivity
  have he : 0 ≤ A*r := by positivity
  have ht' : 0 ≤ 2*t := by positivity
  have hx := mix_sum hy hu ha hd
  have hz := mix_sum hu.del hu ht' he
  have h := cross_bound hx hz
  rw [mix_size hy hu _ hd,mix_size hu.del hu _ he,prod_along hy (hu.mul hd) hz,
    prod_mul,prod_comm V,prod_comm U (along _ _ _),
    prod_along hu.del (hu.mul he) hy,prod_along hu.del (hu.mul he) hu,
    prod_mul,prod_mul,prod_self,hs,prod_comm (remove U) V,
    prod_comm (remove U) U,prod_comm U V] at h
  unfold p at h
  unfold spread
  linarith only [h]

end
end XorOpenProblems.Ladder
