module

public import WeightedCross
public import WeightedSpace

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A single bound for all the channels, including submaximal deletions. -/
open Finset
variable {n : ℕ} {a B C L g D : ℝ}

lemma form_sum_first {u₀ : Fin (n+1) → ℝ} {m : ℝ} {ι : Type} (s : Finset ι) (u : ι → L2Simplex (n+1))
    (r : L2Simplex (n+1)) :
    form u₀ m (∑ i ∈ s,u i) r = ∑ i ∈ s,form u₀ m (u i) r := by
  simp only [form,sum_inner,mul_sum,sum_sub_distrib]

lemma form_sum_second {u₀ : Fin (n+1) → ℝ} {m : ℝ} {ι : Type} (s : Finset ι) (u : ι → L2Simplex (n+1))
    (r : L2Simplex (n+1)) :
    form u₀ m r (∑ i ∈ s,u i) = ∑ i ∈ s,form u₀ m r (u i) := by
  rw [form_symm,form_sum_first]
  exact sum_congr rfl fun _ _ => form_symm _ _

variable {u : Fin (n+2) → ℝ} {v : Fin (n+2) → CSimplex (n+1)}

lemma wave_sum_lower (hu : ∀ i,0 < u i)
    (hb : ∀ i,B ≤ M_var (delWeight u i)*halfMass (v i))
    (hdg : ∀ i,u i*4*diagCost (v i) ≤ D) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hC : 0 ≤ C) (hpair : ∀ i j, PairCost u (B_const u) v i j C)
    (p : Fin (n+2) → ℝ → ℝ) (hp : ∀ i,Local a (p i)) (h0 : ∀ i,MeanZero a (p i)) :
    let lifts := fun i => wave i (v i) (hp i).toBFn
    let X := ∑ i,lifts i
    (B-(D+2*(↑(n+2:ℕ):ℝ)*C)*a)*(∑ i,bill a (p i))
      ≤ form u (B_const u) X X := by
  intro lifts X
  let c := B-D*a
  let w := fun i => bill a (p i)
  let F := fun i j => (if j=i then c*w i else 0) - C*a*(w i+w j)
  have h1 (i j) : F i j ≤ form u (B_const u) (lifts i) (lifts j) := by
    unfold F
    by_cases hj : j=i
    · subst j
      rw [ite_eq_left (rfl : i=i)]
      exact (sub_le_self _ (mul_nonneg (mul_nonneg hC ha.le)
        (add_nonneg (bill_nonneg _ _) (bill_nonneg _ _)))).trans
        (le_trans (mul_le_mul_of_nonneg_right
          (sub_le_sub (hb i) (mul_le_mul_of_nonneg_right (hdg i) ha.le)) (bill_nonneg _ _))
          (lift_lower hu i (v i) (hp i) (h0 i) ha.le ha'))
    rw [ite_eq_right hj,zero_sub]
    exact (abs_le.mp (hpair i j hj a ha ha' _ _ (hp i) (hp j) (h0 i) (h0 j))).1
  have h2 : ∑ i,∑ j, F i j ≤ form u (B_const u) X X := by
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

lemma wave_mixed (r : L2Simplex (n+2)) (hf : Free a v r) (ha : 0 < a) (ha' : a ≤ 1/4) (hg : 0 < g)
    (hcost : ∀ i, LiftCost u v i L)
     (hr : ∀ i, ‖band i a r‖^2 ≤ g*form u (B_const u) r r)
    (i : Fin (n+2)) {p : ℝ → ℝ} (hp : Local a p) (h0 : MeanZero a p)
    {d : ℝ} (hd : 0 ≤ d) :
    -2*d*form u (B_const u) r (wave i (v i) hp.toBFn) ≤ form u (B_const u) r r + g*d^2*L*a*bill a p := by
  let w := wave i (v i) hp.toBFn
  let z := diffOp u (M_var (delWeight u i)) w
  have he : form u (B_const u) r w = ⟪band i a r,z⟫ := by
    rw [band_symm]
    unfold z w
    rw [wave_support u _ i (v i) hp h0,diff_pair,form,form,
       real_inner_comm (wave i (v i) hp.toBFn) r,hf i p hp, mul_zero,mul_zero]
  have hneg : -form u (B_const u) r w ≤ ‖band i a r‖*‖z‖ := by
    rw [he]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hq : ‖z‖^2 ≤ L*a*bill a p := hcost i a ha ha' p hp h0
  apply le_of_mul_le_mul_left _ hg
  change g*(-2*d*form u (B_const u) r w) ≤ _
  linarith only [sq_nonneg (‖band i a r‖-g*d*‖z‖),hr i,
    mul_le_mul_of_nonneg_left hq (sq_nonneg (g*d)),
    mul_le_mul_of_nonneg_left hneg (mul_nonneg hg.le hd)]

theorem total_nonneg (hu : ∀ i,0 < u i)
    (hb : ∀ i,B ≤ M_var (delWeight u i)*halfMass (v i))
    (hdg : ∀ i,u i*4*diagCost (v i) ≤ D) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hC : 0 ≤ C) (hpair : ∀ i j, PairCost u (B_const u) v i j C)
    (hcost : ∀ i, LiftCost u v i L) (hg : 0 < g)
    (hsmall : (D + 2*(↑(n+2:ℕ):ℝ)*C + g*(↑(n+2:ℕ):ℝ)*L)*a ≤ B)
    (r : L2Simplex (n+2)) (hf : Free a v r)
    (hr : ∀ i, ‖band i a r‖^2 ≤ g*form u (B_const u) r r)
    (p : Fin (n+2) → ℝ → ℝ) (hp : ∀ i,Local a (p i)) (h0 : ∀ i,MeanZero a (p i)) :
    let X := ∑ i,wave i (v i) (hp i).toBFn
    0 ≤ form u (B_const u) (X+r) (X+r) := by
  intro X
  let d : ℝ := ↑(n+2:ℕ)
  have hd : 0 < d := by unfold d;positivity
  let W := ∑ i,bill a (p i)
  have hw : 0 ≤ W := sum_nonneg (fun _ _ => bill_nonneg _ _)
  have hu := wave_sum_lower hu hb hdg ha ha' hC hpair p hp h0
  change (B-(D+2*d*C)*a)*W ≤ form u (B_const u) X X at hu
  have hm := sum_le_sum (s:=univ) (fun i _ =>
    wave_mixed r hf ha ha' hg hcost hr i (hp i) (h0 i) hd.le)
  rw [←mul_sum,←form_sum_second,sum_add_distrib,sum_const,card_univ,
       Fintype.card_fin,nsmul_eq_mul,←mul_sum] at hm
  change -2*d*form u (B_const u) r X ≤ d*form u (B_const u) r r + g*d^2*L*a*W at hm
  change (D+2*d*C+g*d*L)*a ≤ B at hsmall
  rw [form_add,form_symm X (X+r),form_symm r (X+r),form_add,form_add,form_symm X r]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hm,mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_left hsmall (mul_nonneg hd.le hw)]

end
end XorOpenProblems.Weighted
