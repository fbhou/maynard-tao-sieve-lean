module

public import MaynardTaoAnalytic.ProductCovariance

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform empirical control about the exact mean of a product law.
The unnormalized error is summed before using the grid bound. -/
open Finset
variable {n : ℕ} {b q α : ℝ} {v : Vec (n+1)} {S : Finset ℝ}

def noise (b : ℝ) (v : Vec n) (S : Finset ℝ) (x : Vec n) :=
  ∑ q ∈ S,(cdf (quant b x) q-center v q)^2

lemma cdf_diff (b q : ℝ) (v x : Vec n) :
    cdf (quant b x) q - center v q = (∑ i,fluct b (v i) q (x i))/(n:ℝ) := by
  rw [cdf,center,← sub_div,← cdf_sum,← Finset.sum_sub_distrib]
  simp only [fluct,event,Set.indicator,quant,Set.mem_Iic,hit]

lemma Cut.variance (hv : Cut v) (hb : 0 < b) (hq : 0 ≤ q) :
    let g := fun x => law b v x * (cdf (quant b x) q - center v q)^2
    Integrable g ∧ (∫ x,g x) ≤ 1/(↑(n+1:ℕ):ℝ) := by
  intro g
  let f := fun i j x => law b v x * (fluct b (v i) q (x i)*fluct b (v j) q (x j))
  have he : g = fun x => (∑ i,∑ j,f i j x)/(↑(n+1:ℕ):ℝ)^2 := by
    ext x
    unfold g f
    rw [cdf_diff,div_pow,sq (∑ i,fluct b (v i) q (x i)),← mul_div_assoc,sum_mul]
    simp only [Finset.mul_sum]
  have hf (i j) : Integrable (f i j) := hv.second_int hb hq i j
  have hi (i) (_ : i ∈ univ) := integrable_finsetSum univ (fun j _ => hf i j)
  rw [he]
  refine ⟨(integrable_finsetSum univ hi).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hi]
  have h (i : Fin (n+1)) :
      (∫ x,∑ j,f i j x) ≤ 1 := by
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    exact (sum_le_sum (s:=univ) (fun j _ => hv.second hb hq i j)).trans_eq (by simp)
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun i _ => h i)) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp

lemma Cut.noise_int (hv : Cut v) (hb : 0 < b) (hs : Grid α S) :
    Integrable (fun x => law b v x * noise b v S x) := by
  simp only [noise,mul_sum]
  exact integrable_finsetSum S (fun q h => (hv.variance hb (hs.valid q h).1).1)

lemma Cut.noise_bound (hv : Cut v) (hb : 0 < b) (hs : Grid α S) :
    (∫ x,law b v x * noise b v S x) ≤ (3/α)*(1/(↑(n+1:ℕ):ℝ)) := by
  simp only [noise,mul_sum]
  rw [integral_finsetSum _ (fun q h => (hv.variance hb (hs.valid q h).1).1)]
  refine (sum_le_sum (fun q h => (hv.variance hb (hs.valid q h).1).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs.bound (by positivity)

lemma noise_nonneg (v x : Vec n) (b : ℝ) (S : Finset ℝ) : 0 ≤ noise b v S x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma noise_test {v x : Vec n} (ha : 0 < α) (hn : noise b v S x < α^2) {q : ℝ} (hq : q ∈ S) :
    |cdf (quant b x) q-center v q| < α := by
  have h := (single_le_sum (f:=fun r => (cdf (quant b x) r-center v r)^2)
    (fun i _ => sq_nonneg _) hq).trans_lt hn
  rw [← sq_abs] at h
  exact lt_of_pow_lt_pow_left₀ 2 ha.le h

end
end MaynardTaoAnalytic.Gap

