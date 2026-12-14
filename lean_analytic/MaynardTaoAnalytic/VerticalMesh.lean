module

public import MaynardTaoAnalytic.HorizontalLoss

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite vertical mesh. Changing the slope used at each point costs
at most two endpoint values divided by the number of intervals. -/
variable {m n j : ℕ} {L : ℝ} {f g : ℕ → ℝ}

def mean (m : ℕ) (f : ℕ → ℝ) := (∑ j ∈ Finset.range m,f j)/(m:ℝ)
def node (n j : ℕ) := 1+(j:ℝ)/n
def level (n j : ℕ) := node n (j+1)

lemma mean_mono (h : ∀ j,j<m → f j ≤ g j) : mean m f ≤ mean m g := by
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)

lemma mean_add (m : ℕ) (f g : ℕ → ℝ) :
    mean m (fun j => f j + g j)=mean m f+mean m g := by
  rw [mean,Finset.sum_add_distrib,add_div];rfl

lemma mean_mul (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    mean m (fun j => a*f j)=a*mean m f := by
  rw [mean,← Finset.mul_sum,mul_div_assoc];rfl

lemma mean_const (hm : 1 ≤ m) (a : ℝ) : mean m (fun _ => a)=a := by
  have hp : 0 < (m:ℝ) := by positivity
  simp only [mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hp.ne'

lemma mean_le (hm : 1 ≤ m) (hf : ∀ j,j<m → f j ≤ L) :
    mean m f ≤ L := (mean_mono hf).trans_eq (mean_const hm L)

lemma le_mean (hm : 1 ≤ m) (hf : ∀ j,j<m → L ≤ f j) :
    L ≤ mean m f := (mean_const hm L).symm.le.trans (mean_mono hf)

lemma node_lo (n j : ℕ) : 1 ≤ node n j := le_add_of_nonneg_right (by positivity)

lemma node_pos (n j : ℕ) : 0 < node n j := zero_lt_one.trans_le (node_lo n j)

lemma node_step (n j : ℕ) : level n j-node n j=1/(n:ℝ) := by
  unfold level node
  push_cast
  rw [add_div];ring

lemma node_le (n j : ℕ) : node n j ≤ level n j :=
  sub_nonneg.mp ((node_step n j).symm ▸ (by positivity : (0:ℝ) ≤ 1/(n:ℝ)))

lemma level_le (hj : j<m) (n : ℕ) : level n j ≤ 1+(m:ℝ)/n :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg _))

lemma mesh_loss (hm : 1 ≤ m) (hs : ∀ j,j<m → level n j ≤ 2)
    (h₀ : f 0 ≤ L) (h₁ : 0 ≤ f m) (hd : ∀ j,j<m → f (j+1) ≤ f j) :
    mean m (fun j => level n j*f j) ≤
      mean m (fun j => level n j*f (j+1))+2*L/(m:ℝ) := by
  have h₂ : ∑ j ∈ Finset.range m,level n j*f j -
      ∑ j ∈ Finset.range m,level n j*f (j+1) ≤ 2*(f 0-f m) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_range_sub' f m,Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := Finset.mem_range.mp hj
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hs j h) (sub_nonneg.mpr (hd j h))
  rw [mean,mean,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end
end MaynardTaoAnalytic.Relative.Adapt

