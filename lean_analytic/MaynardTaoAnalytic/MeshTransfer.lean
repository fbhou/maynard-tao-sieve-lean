module

public import MaynardTaoAnalytic.MeshPotential

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Average the transfer inequality vertically. The discrepancy between
the shifted and unshifted slopes contributes at most 4/(m(N+1)). -/
variable {n k m N h : ℕ} {L r : ℝ} {v : Fin h → ℝ}

def penalty (m : ℕ) (r : ℝ) := 2*r+4/(m:ℝ)
def shiftedBill (n m N : ℕ) (L : ℝ) (v : Fin h → ℝ) :=
  mean m (fun j => level n j*tax N L v (node n j))

namespace Frame
variable (F : Frame n k m L r)
include F

lemma slope_boundary (hi : n ≤ N) (hv : ∀ i,0<v i) :
    shiftedBill n m N L v ≤ bill n m N L v+2*L/(m:ℝ) := by
  have hn := F.start.trans hi
  apply mesh_loss (f:=fun j => tax N L v (node n j)) F.width F.top
  · exact (tax_range hn F.pos hv (node_pos n 0)).2
  · exact (tax_range hn F.pos hv (node_pos n m)).1
  exact fun j _ => tax_anti hn F.pos hv (node_pos n j) (node_le n j)

lemma tariff_boundary (hi : n ≤ N) :
    tariff N*(2*L/(m:ℝ)) ≤ (1/(↑(N+1:ℕ):ℝ))*(4/(m:ℝ)) := by
  have hm := F.width
  have hn := F.start.trans hi
  have hp := norm_pos (by omega : 1 ≤ N)
  have he := F.norm hi
  have hl := F.pos
  have hN : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have ha : L*((N:ℝ)+1) ≤ 2*N*Mk_val N :=
    (mul_le_mul he (by linarith : (N:ℝ)+1 ≤ 2*N) (by positivity) hp.le).trans_eq (mul_comm _ _)
  rw [tariff,Nat.cast_succ]
  field_simp
  linarith only [ha]

theorem transfer (hi : n ≤ N) (hi' : N+1 ≤ n+k) (hv : ∀ i,0<v i) :
    potential n m (N+1) L v +
        (1/(↑(N+1:ℕ):ℝ))*sample n m (defect (N+1) L v)/2 ≤
      potential n m N L v + (1/(↑(N+1:ℕ):ℝ))*penalty m r := by
  have hn := F.start.trans hi
  let z := 1/(↑(N+1:ℕ):ℝ)
  have hd (j : ℕ) (hj : j<m) :
      gain (N+1) L v (level n j) + (z/2)*defect (N+1) L v (level n j) +
          tariff (N+1)*(level n j*tax (N+1) L v (level n j)) ≤
        gain N L v (level n j) + tariff N*(level n j*tax N L v (node n j)) + z*(2*r) := by
    have hs := F.scale_range (by omega : n ≤ N+1) hi' hj
    have hh := horizontal (show 3 ≤ N+1 by omega) F.pos hv (node_pos n (j+1)) (node_pos n j)
      (F.mesh_bound hi hj) hs.1 hs.2 F.regular (F.drift (N+1) (by omega) hi')
    rw [Nat.add_sub_cancel] at hh
    rw [div_mul_eq_mul_div, mul_div_assoc];exact hh
  have ha := mean_mono hd
  simp only [mean_add,mean_mul,mean_const F.width] at ha
  have hb := mul_le_mul_of_nonneg_left (F.slope_boundary hi hv)
    (tariff_pos (by omega : 1 ≤ N)).le
  have ht := F.tariff_boundary hi
  unfold potential sample bill
  unfold bill shiftedBill at hb
  unfold penalty
  dsimp [z] at ha
  linarith only [ha,hb,ht]

end Frame

end
end MaynardTaoAnalytic.Relative.Adapt

