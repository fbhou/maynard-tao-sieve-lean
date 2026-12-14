module

public import MaynardTaoAnalytic.QuantileScore

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Explicit bounds for the expected exceptional score. -/
open Moments Finset
variable {n : ℕ} {N T α lam b : ℝ} {S : Finset ℝ} {f : L2Simplex (n+2)}

structure Narrow (n : ℕ) (N T α : ℝ) : Prop extends Params n N T α where
  tiny : α ≤ 1/10000
  large : 96*(T+1) ≤ N*α^5

lemma Narrow.large_one (hn : Narrow n N T α) : 1 ≤ N*α := by
  have h := pow_le_of_le_one hn.small.le (by linarith [hn.tiny] : α ≤ 1) (by norm_num : (5:ℕ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left h hn.npos.le,hn.large,hn.pos]

lemma Narrow.n_one (hn : Narrow n N T α) : 1 ≤ N := by
  rw [hn.dim];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma grid_int (b : ℝ) (ha : 0 < α) (S : Finset ℝ) (f : L2Simplex n) :
    Integrable (fun x => gridScore b α S x * f x^2) (μSimplex n) := by
  simp only [gridScore,sum_mul,add_mul]
  exact integrable_finsetSum _ fun _ _ =>
    ((event_band measurableSet_Iic).exceptional_int b ha f).add
    ((event_band measurableSet_Ioi).exceptional_int b ha f)

lemma end_int (b : ℝ) (hn : 0 < N) (a : ℝ) (f : L2Simplex n) :
    Integrable (fun x => endScore b N a x * f x^2) (μSimplex n) := by
  simp only [endScore,mul_assoc,add_mul]
  have h := guard_band hn a
  exact (((h.avg_test b n).ev_int f).add ((h.reflect.avg_test b n).ev_int f)).const_mul _

lemma score_int (b : ℝ) (hn : 0 < N) (ha : 0 < α) (S : Finset ℝ) (f : L2Simplex n) :
    Integrable (fun x => score b N α S x * f x^2) (μSimplex n) := by
  simp only [score,add_mul]
  exact (grid_int b ha S f).add (end_int b hn _ f)

lemma Narrow.grid (hn : Narrow n N T α) (hf : Branch lam f) (hs : Grid α S)
    (hl : lam ≤ T) (hd : T-lam ≤ 1/N^2) :
    E f (gridScore (N*T) α S) ≤ 1/16 := by
  have he (q : ℝ) (_ : q ∈ S) :=
    Relative.plusInt ((event_band (measurableSet_Iic (a:=q))).exceptional_int (N*T) hn.small f)
      ((event_band (measurableSet_Ioi (a:=q))).exceptional_int (N*T) hn.small f)
  unfold E
  simp only [gridScore,sum_mul,add_mul]
  rw [integral_finsetSum _ he]
  let z := (T+1)/(N*α^4)
  have hz (q : ℝ) : (∫ x,exceptional (N*T) α (event (Set.Iic q)) x * f x^2 +
      exceptional (N*T) α (event (Set.Ioi q)) x * f x^2 ∂μSimplex (n+2)) ≤ z+z := by
    rw [integral_add ((event_band measurableSet_Iic).exceptional_int _ hn.small _)
      ((event_band measurableSet_Ioi).exceptional_int _ hn.small _)]
    exact add_le_add (hn.toParams.exceptional_bound hf (event_band measurableSet_Iic) hl hd)
      (hn.toParams.exceptional_bound hf (event_band measurableSet_Ioi) hl hd)
  refine (sum_le_sum (fun q _ => hz q)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hN := hn.npos
  have hT := hn.pos
  have ha := hn.small
  unfold z
  refine (mul_le_mul_of_nonneg_right hs.bound (by positivity)).trans ?_
  field_simp
  linarith only [hn.large]

lemma Narrow.end_bound (hn : Narrow n N T α) (hf : Branch lam f)
    (hd : T-lam ≤ 1/N^4) :
    E f (endScore (N*T) N (10*α)) ≤ 1/16 := by
  have hN := hn.npos
  have ha := hn.small
  let g := guardFn N (10*α)
  have hg : Band g := guard_band hN _
  have hu : mean g ≤ 10*α/N :=
    guard_mean hN (by positivity) (by linarith [hn.tiny])
  have hd' : N/α*(T-lam) ≤ 10*α/N := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ N/α)).trans ?_
    field_simp
    nlinarith [one_le_pow₀ hn.large_one (n:=2),show 1 ≤ N*α by exact hn.large_one]
  have h₁ := hn.toParams.mean_bound hf hg
  have h₂ := hn.toParams.mean_bound hf hg.reflect
  rw [reflected_mean] at h₂
  have he : E f (endScore (N*T) N (10*α)) =
      N/(128*(10*α))*(E f (avg (N*T) g)+E f (avg (N*T) (reflected g))) := by
    simp only [E,endScore,mul_assoc,add_mul]
    rw [integral_const_mul,integral_add ((hg.avg_test _ _).ev_int _) ((hg.reflect.avg_test _ _).ev_int _)]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (show E f (avg (N*T) g)+E f (avg (N*T) (reflected g))
    ≤ 8*(10*α/N) by linarith) (by positivity)) ?_
  exact le_of_eq (by field_simp;norm_num)

theorem Narrow.total_score (hn : Narrow n N T α) (hf : Branch lam f)
    (hl : lam ≤ T) (hd : T-lam ≤ 1/N^4) (hs : Grid α S) :
    E f (score (N*T) N α S) ≤ 1/8 := by
  have hN := hn.npos
  have h₁ : T-lam ≤ 1/N^2 := hd.trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ hn.n_one (by norm_num)))
  have he : E f (score (N*T) N α S) =
      E f (gridScore (N*T) α S) + E f (endScore (N*T) N (10*α)) := by
    simp only [E,score,add_mul]
    rw [integral_add (grid_int _ hn.small _ _) (end_int _ hN _ _)]
  rw [he];linarith [hn.grid hf hs hl h₁,hn.end_bound hf hd]

end
end MaynardTaoAnalytic.Gap

