module

public import WaveCross

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Summing the channel estimates and absorbing the mixed term. -/
open Finset
variable {n : ℕ} {a B C L g : ℝ} {v : CSimplex n}

lemma form_sum_first {ι : Type} (s : Finset ι) (u : ι → L2Simplex (n+1))
    (r : L2Simplex (n+1)) :
    form n (∑ i ∈ s,u i) r = ∑ i ∈ s,form n (u i) r := by
  simp only [form,sum_inner,mul_sum,sum_sub_distrib]

lemma form_sum_second {ι : Type} (s : Finset ι) (u : ι → L2Simplex (n+1))
    (r : L2Simplex (n+1)) :
    form n r (∑ i ∈ s,u i) = ∑ i ∈ s,form n r (u i) := by
  rw [form_symm,form_sum_first]
  exact sum_congr rfl fun _ _ => form_symm _ _

lemma wave_sum_lower {v : CSimplex (n+1)} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hC : 0 ≤ C) (hpair : ∀ i j, PairCost v i j C)
    (p : Fin (n+2) → ℝ → ℝ) (hp : ∀ i,Local a (p i)) (h0 : ∀ i,MeanZero a (p i)) :
    let u := fun i => wave i v (hp i).toBFn
    let X := ∑ i,u i
    (baseCost v-(4*diagCost v+2*(↑(n+2:ℕ):ℝ)*C)*a)*(∑ i,bill a (p i))
      ≤ form (n+1) X X := by
  intro u X
  let c := baseCost v-4*diagCost v*a
  let w := fun i => bill a (p i)
  let F := fun i j => (if j=i then c*w i else 0) - C*a*(w i+w j)
  have h1 (i j) : F i j ≤ form (n+1) (u i) (u j) := by
    unfold F
    by_cases hj : j=i
    · subst j
      rw [ite_eq_left (rfl : i=i)]
      exact (sub_le_self _ (mul_nonneg (mul_nonneg hC ha.le)
        (add_nonneg (bill_nonneg _ _) (bill_nonneg _ _)))).trans
        (lift_lower i v (hp i) (h0 i) ha.le ha')
    rw [ite_eq_right hj,zero_sub]
    exact (abs_le.mp (hpair i j hj a ha ha' _ _ (hp i) (hp j) (h0 i) (h0 j))).1
  have h2 : ∑ i,∑ j, F i j ≤ form (n+1) X X := by
    unfold X
    rw [form_sum_first]
    apply sum_le_sum
    intro i _
    rw [form_sum_second]
    exact sum_le_sum (fun j _ => h1 i j)
  have h3 (i) : ∑ j, F i j = c*w i-C*a*(((n+2:ℕ):ℝ)*w i+∑ j,w j) := by
    unfold F
    rw [sum_sub_distrib,←mul_sum,sum_add_distrib,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
    simp
  refine le_trans (le_of_eq ?_) h2
  simp_rw [h3]
  rw [sum_sub_distrib,← mul_sum,←mul_sum,sum_add_distrib,←mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold c w
  ring

lemma wave_mixed (ha : 0 < a) (ha' : a ≤ 1/4) (hg : 0 < g)
    (hcost : ∀ i, LiftCost v i L)
    (r : L2Simplex (n+1)) (hr : ∀ i, ‖band i a r‖^2 ≤ g*form n r r)
    (i : Fin (n+1)) {p : ℝ → ℝ} (hp : Local a p) (h0 : MeanZero a p)
    {d : ℝ} (hd : 0 ≤ d) :
    -2*d*form n r (wave i v hp.toBFn) ≤ form n r r + g*d^2*L*a*bill a p := by
  let w := wave i v hp.toBFn
  let z := diffOp n w
  have he : form n r w = ⟪band i a r,z⟫ := by
    rw [←diff_pair,band_symm]
    unfold z w
    rw [wave_support i v hp h0]
  have hneg : -form n r w ≤ ‖band i a r‖*‖z‖ := by
    rw [he]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hq : ‖z‖^2 ≤ L*a*bill a p := hcost i a ha ha' p hp h0
  apply le_of_mul_le_mul_left _ hg
  change g*(-2*d*form n r w) ≤ _
  linarith only [sq_nonneg (‖band i a r‖-g*d*‖z‖),hr i,
    mul_le_mul_of_nonneg_left hq (sq_nonneg (g*d)),
    mul_le_mul_of_nonneg_left hneg (mul_nonneg hg.le hd)]

theorem total_nonneg {v : CSimplex (n+1)} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hC : 0 ≤ C) (hpair : ∀ i j, PairCost v i j C)
    (hcost : ∀ i, LiftCost v i L) (hg : 0 < g)
    (hsmall : (4*diagCost v + 2*(↑(n+2:ℕ):ℝ)*C + g*(↑(n+2:ℕ):ℝ)*L)*a ≤ baseCost v)
    (r : L2Simplex (n+2))
    (hr : ∀ i, ‖band i a r‖^2 ≤ g*form (n+1) r r)
    (p : Fin (n+2) → ℝ → ℝ) (hp : ∀ i,Local a (p i)) (h0 : ∀ i,MeanZero a (p i)) :
    let X := ∑ i,wave i v (hp i).toBFn
    0 ≤ form (n+1) (X+r) (X+r) := by
  intro X
  let d : ℝ := ↑(n+2:ℕ)
  have hd : 0 < d := by unfold d;positivity
  let W := ∑ i,bill a (p i)
  have hw : 0 ≤ W := sum_nonneg (fun _ _ => bill_nonneg _ _)
  have hu := wave_sum_lower ha ha' hC hpair p hp h0
  change (baseCost v-(4*diagCost v+2*d*C)*a)*W ≤ form (n+1) X X at hu
  have hm := sum_le_sum (s:=univ) (fun i _ =>
    wave_mixed ha ha' hg hcost r hr i (hp i) (h0 i) hd.le)
  rw [←mul_sum,←form_sum_second,sum_add_distrib,sum_const,card_univ,
       Fintype.card_fin,nsmul_eq_mul,←mul_sum] at hm
  change -2*d*form (n+1) r X ≤ d*form (n+1) r r + g*d^2*L*a*W at hm
  change (4*diagCost v+2*d*C+g*d*L)*a ≤ baseCost v at hsmall
  rw [form_add,form_symm X (X+r),form_symm r (X+r),form_add,form_add,form_symm X r]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hm,mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_left hsmall (mul_nonneg hd.le hw)]

end
end XorOpenProblems.Count

