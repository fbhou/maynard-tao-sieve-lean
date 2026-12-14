module

public import MaynardTaoAnalytic.QuantileLog
public import MaynardTaoAnalytic.ProductDensity

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Comparing the product density at two typical scales. -/
open Set
variable {n : ℕ} {a N b : ℝ} {u v : Vec n}

def price (N a : ℝ) := N*a*(-log a)

lemma log_size (ha : 0 < a) (ha' : a ≤ 1/1000) : 1 ≤ -log a := by
  have h : a ≤ exp (-1) := by
    rw [Real.exp_neg,← one_div]
    exact ha'.trans (one_div_le_one_div_of_le (exp_pos _) (by linarith [Real.exp_one_lt_d9]))
  linarith [(Real.log_le_iff_le_exp ha).mpr h]

lemma price_ge (hn : 0 ≤ N) (ha : 0 < a) (ha' : a ≤ 1/1000) :
    N*a ≤ price N a := le_mul_of_one_le_right (by positivity) (log_size ha ha')

lemma cost_decomp (ha : 0 < a) (hu : ∀ i,u i < 1) :
    costLog u = (∑ i,capLog a (u i)) + ∑ i,endCost a (1-u i) := by
  rw [costLog,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := sub_pos.mpr (hu i)
  unfold capLog endCost
  rcases le_total a (1-u i) with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr (Real.log_le_log ha h)),add_zero]
  rw [max_eq_left h,max_eq_left (sub_nonneg.mpr (Real.log_le_log hp h))];ring

lemma Typical.cost_le (ht : Typical u a) (hn : N = n) (hn0 : 0 < N)
    (ha : 0 < a) (ha' : a ≤ 1/1000) : costLog u ≤ N + 129*price N a := by
  have hq := (abs_le.mp (cap_comparison hn hn0 ha (by linarith)
    (fun i => (ht.inside i).1.le) ht.cdf)).2
  have hr := ht.right
  rw [← hn] at hr
  rw [cost_decomp ha (fun i => (ht.inside i).2)]
  have hp := price_ge hn0.le ha ha'
  unfold price at *
  linarith [mul_pos hn0 ha]

lemma cost_ge (hv : near v (10*a)) (hn : N = n) (hn0 : 0 < N)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (hx : ∀ i,0 ≤ v i) (hy : ∀ i,v i < 1) :
    N-11*price N a ≤ costLog v := by
  have hq := (abs_le.mp (cap_comparison hn hn0 ha (by linarith) hx hv)).1
  have h₁ : 0 ≤ ∑ i,endCost a (1-v i) := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hp := price_ge hn0.le ha ha'
  rw [cost_decomp ha hy];unfold price at *;linarith

lemma density_formula (hb : 0 < b) {x : Vec n} (hx : ∀ i,0 ≤ x i) :
    density b x = b^n * exp (-2*costLog (quant b x)) := by
  have he (i) : shape b (x i)^2 = b*exp (-2 * -log (1-quant b x i)) := by
    rw [shape,indicator_of_mem (show x i ∈ Ici (0:ℝ) from hx _),div_pow,sq_sqrt hb.le,
      quant,quantile,sub_sub_cancel,neg_mul_neg,two_mul,exp_add,
      exp_log (inv_pos.mpr (by have := hx i;positivity))]
    simp only [div_eq_mul_inv,← sq,inv_pow]
  unfold density costLog
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.mul_sum,Real.exp_sum]

lemma density_compare (hb : 0 < b) {x y : Vec n} (hx : x ∈ simplex n)
    (hy : ∀ i,0 ≤ y i) (ht : Typical (quant b x) a) (hv : near (quant b y) (10*a))
    (hn : N = n) (hn0 : 0 < N) (ha : 0 < a) (ha' : a ≤ 1/1000) :
    exp (-280*price N a)*density b y ≤ density b x := by
  have h₀ (i) : 0 ≤ quant b y i := by
    rw [quant,quantile_formula hb.le (hy _)]
    have h := hy i;positivity
  have h₁ (i) : quant b y i < 1 := by
    have h := hy i
    exact sub_lt_self _ (by positivity : 0 < (1+b*y i)⁻¹)
  have hu := ht.cost_le hn hn0 ha ha'
  have hw := cost_ge hv hn hn0 ha ha' h₀ h₁
  rw [density_formula hb hy,density_formula hb hx.1,mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end
end MaynardTaoAnalytic.Gap

