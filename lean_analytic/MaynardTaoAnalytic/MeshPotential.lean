module

public import MaynardTaoAnalytic.VerticalMesh

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The averaged gain includes a boundary term for the supporting slope.
This term is positive and at most 2/n at the starting dimension. -/
variable {n k m N h j : ℕ} {L r : ℝ} {v : Fin h → ℝ}

structure Frame (n k m : ℕ) (L r : ℝ) : Prop where
  start : 2 ≤ n
  width : 1 ≤ m
  large : 2 ≤ L
  initial : Mk_val n = L
  upper : Mk_val (n+k) ≤ 2*L
  top : ∀ j,j<m → level n j ≤ 2
  regular : 0 ≤ r
  drift : ∀ N,n < N → N ≤ n+k → baseLoss N ≤ r

def sample (n m : ℕ) (f : ℝ → ℝ) := mean m (fun j => f (level n j))
def bill (n m N : ℕ) (L : ℝ) (v : Fin h → ℝ) :=
  mean m (fun j => level n j*tax N L v (level n j))
def potential (n m N : ℕ) (L : ℝ) (v : Fin h → ℝ) :=
  sample n m (gain N L v)+tariff N*bill n m N L v

namespace Frame
variable (F : Frame n k m L r)
include F

lemma pos : 0 < L := by linarith [F.large]

lemma norm (hi : n ≤ N) : L ≤ Mk_val N := F.initial ▸ Mk_val_mono hi

lemma scale_range (hi : n ≤ N) (hi' : N ≤ n+k) (hj : j<m) :
    1/2 ≤ scale N L (level n j) ∧ scale N L (level n j) ≤ 2 := by
  have hp := norm_pos (show 1 ≤ N from le_trans (by linarith [F.start]) hi)
  have hu := (Mk_val_mono hi').trans F.upper
  have hb : 1/2 ≤ base N L := (le_div_iff₀ hp).mpr (by linarith)
  have hc : base N L ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [F.norm hi])
  rw [scale]
  refine ⟨?_,?_⟩
  · exact hb.trans (le_mul_of_one_le_left (by linarith) (node_lo n (j+1)))
  exact (mul_le_of_le_one_right (node_pos n (j+1)).le hc).trans (F.top j hj)

lemma mesh_bound (hi : n ≤ N) (hj : j<m) :
    level n j - node n j ≥ level n j * tariff N := by
  have hn : 2 ≤ n := F.start
  have h : 0 < (n:ℝ) := by positivity
  have hx := tariff_anti (by omega : 1 ≤ n) hi
  have hp := tariff_pos (N:=N) (by omega)
  rw [node_step]
  refine (mul_le_mul (F.top j hj) hx hp.le (by norm_num)).trans ?_
  rw [tariff,F.initial]
  have hl := F.pos
  field_simp
  exact F.large

lemma bill_nonneg (hi : n ≤ N) (hv : ∀ i,0<v i) :
    0 ≤ bill n m N L v := by
  refine le_mean F.width fun j _ => ?_
  exact mul_nonneg (node_pos n (j+1)).le
    (tax_range (F.start.trans hi) F.pos hv (node_pos n (j+1))).1

lemma le_potential (hi : n ≤ N) (hv : ∀ i,0<v i) :
    sample n m (gain N L v) ≤ potential n m N L v := by
  have hn := F.start
  exact le_add_of_nonneg_right (mul_nonneg (tariff_pos (by omega : 1 ≤ N)).le
    (F.bill_nonneg hi hv))

lemma initial_upper (hv : ∀ i,0<v i) :
    potential n m n L v ≤ extra n v + 2/(n:ℝ) := by
  have hn := F.start
  have hn' : 1 ≤ n := by omega
  refine add_le_add (mean_le F.width fun j _ => ?_) ?_
  · refine (gain_anti hn F.pos hv zero_lt_one (node_lo n (j+1))).trans_eq ?_
    rw [← F.initial,same hn']
  have hb : bill n m n L v ≤ 2*L := by
    refine mean_le F.width fun j hj => ?_
    have hh := tax_range hn F.pos hv (node_pos n (j+1))
    exact mul_le_mul (F.top j hj) hh.2 hh.1 (by norm_num)
  refine (mul_le_mul_of_nonneg_left hb (tariff_pos hn').le).trans_eq ?_
  have hl := F.pos
  rw [tariff,F.initial];field_simp

end Frame

end
end MaynardTaoAnalytic.Relative.Adapt

