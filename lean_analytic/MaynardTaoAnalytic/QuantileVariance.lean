module

public import MaynardTaoAnalytic.QuantileCovariance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Mean-square convergence of the empirical quantile counts for
positive top eigenvectors. -/
open Set Topology
variable {n : ℕ} {f : L2Simplex (n+2)} {q : ℝ}

def empirical (q : ℝ) (x : Vec (n+2)) :=
  ((Finset.univ.filter fun i => quantile (scale n) (x i) ≤ q).card:ℝ) / ((n+2:ℕ):ℝ)

lemma empirical_center (q : ℝ) (x : Vec (n+2)) :
    empirical q x - q = (∑ i, centered (scale n) q (x i)) / ((n+2:ℕ):ℝ) := by
  have h : ∑ i, hit (scale n) q (x i) =
      ((Finset.univ.filter fun i => quantile (scale n) (x i) ≤ q).card:ℝ) := by
    unfold hit;rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp only [empirical,centered,Finset.sum_sub_distrib,h,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ (by positivity : ((n+2:ℕ):ℝ) ≠ 0)]

def variance (f : L2Simplex (n+2)) (q : ℝ) :=
  ∫ x, (onSimplex (n+2) f x)^2 * (empirical q x - q)^2

lemma variance_formula (f : L2Simplex (n+2)) (hq : q ∈ Icc (0:ℝ) 1) :
    variance f q = (∑ i,∑ j,covariance f q i j) / ((n+2:ℕ):ℝ)^2 := by
  let Z (i j : Fin (n+2)) (x : Vec (n+2)) :=
    (onSimplex (n+2) f x)^2 * (centered (scale n) q (x i)*centered (scale n) q (x j))
  have hZ (i j) : Integrable (Z i j) volume :=
    integrable_test (L2Simplex.integrable_sq_onSimplex f) (pair_meas _ i j) (pair_le_one hq i j)
  have hsum : (∫ x,∑ i,∑ j,Z i j x) = ∑ i,∑ j,covariance f q i j := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hZ i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ (fun j _ => hZ i j)
  rw [← hsum,← integral_div,variance]
  congr 1;ext x
  rw [empirical_center,div_pow,← mul_div_assoc]
  simp only [Z,← Finset.mul_sum,← Finset.sum_mul,sq,mul_assoc]

theorem variance_bound (hf : Maximizing f) (hq : q ∈ Icc (0:ℝ) 1)
    {β : ℝ} (hβ : 0 < β) :
    variance f q ≤ 1/((n+2:ℕ):ℝ) + (productLoss n + 4*β^2)/(2*β) := by
  rw [variance_formula _ hq]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => covariance_bound hf hq hβ i j))
  refine le_trans (div_le_div_of_nonneg_right h (sq_nonneg _)) ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linarith

theorem maximizing_empirical_variance {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : L2Simplex (n+2)), Maximizing f →
      ∀ q ∈ Icc (0:ℝ) 1, variance f q < ε := by
  let β := ε/8
  have hb : 0 < β := by unfold β; positivity
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn).add
    ((productLoss_limit.add_const (4*β^2)).div_const (2*β))
  have he : 0 + (0 + 4*β^2)/(2*β) < ε := by
    rw [zero_add,zero_add,div_lt_iff₀ (by positivity)]
    unfold β;nlinarith
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn
  intro f hf q hq
  exact (variance_bound hf hq hb).trans_lt hn

end
end MaynardTaoAnalytic.Fock
