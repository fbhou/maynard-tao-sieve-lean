module

public import MaynardTaoAnalytic.CoordinatedScale

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Couple neighboring dimensions at a common physical scale.
A loss in the unit energy share is charged to the supporting slope. -/
open MaynardTaoAnalytic.Append (total)
variable {N h : ℕ} {v : Fin h → ℝ} {a L : ℝ}

def previous (N : ℕ) (a : ℝ) := a*Mk_val (N-1)/Mk_val N
def tariff (N : ℕ) := 1/((N:ℝ)*Mk_val N)
def baseLoss (N : ℕ) := 1-(N:ℝ)*(Mk_val N-Mk_val (N-1))

lemma previous_unit (hn : 2 ≤ N) (a L : ℝ) :
    scale (N-1) L (previous N a)=scale N L a := by
  have hp := norm_pos (N:=N-1) (by omega)
  unfold scale previous base
  field_simp

lemma prev_difference (hn : 2 ≤ N) (ha : 0 < a) :
    0 < previous N a ∧ previous N a ≤ a ∧ a-previous N a ≤ a*tariff N := by
  have hp := norm_pos (N:=N-1) (by omega)
  have ht := norm_pos (N:=N) (by omega)
  have hm := Mk_val_mono (Nat.sub_le N 1)
  have hd : Mk_val N-Mk_val (N-1) ≤ 1/(N:ℝ) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2,show n+2-1=n+1 by omega]
    exact (Mk_increment_lt_inv n).2.le
  unfold previous tariff
  refine ⟨by positivity,(div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left hm ha.le),?_⟩
  have hN : 0 < (N:ℝ) := by positivity
  rw [le_div_iff₀ hN] at hd
  field_simp
  exact hd

lemma previous_gain (hn : 2 ≤ N) (v : Fin h → ℝ) (a L : ℝ) :
    gain (N-1) L v (previous N a) =
      scale N L a * (total (N-1) (tail N L v a)-Mk_val (N-1)) := by
  have he : tail (N-1) L v (previous N a)=tail N L v a := by
    funext i;rw [tail,tail,previous_unit hn]
  rw [gain,previous_unit hn,he,extra]

lemma tax_identity (N : ℕ) (v : Fin h → ℝ) (a L : ℝ) (hn : 2 ≤ N) :
    scale N L a*((N:ℝ)*marked N (tail N L v a)/Mk_val N) =
      scale N L a - a/Mk_val N*tax N L v a := by
  have ht := norm_pos (N:=N) (by omega)
  unfold tax scale base
  field_simp;ring

lemma shifted_step (hn : 2 ≤ N) (hv : ∀ i,0<v i) (hs : 0 < scale N L a) :
    gain N L v a + scale N L a/(N:ℝ)*defect N L v a + a*tariff N*tax N L v a ≤
      gain (N-1) L v (previous N a) + scale N L a/(N:ℝ)*baseLoss N := by
  have hm := norm_pos (N:=N) (by omega)
  have hN : 0 < (N:ℝ) := by positivity
  have ht : Mk_val N ≤ value N L v a :=
    prefix_Mk_le (fun i => (tail_pos hv hs i).le)
  have hj := (marked_spec hn (tail_pos hv hs)).pos
  have he := div_le_div_of_nonneg_left (mul_nonneg hN.le hj) hm ht
  have h₀ := mul_le_mul_of_nonneg_left he hs.le
  rw [tax_identity N v a L hn] at h₀
  rw [previous_gain hn]
  have h₁ : gain N L v a=scale N L a*(value N L v a-Mk_val N) := rfl
  rw [h₁,defect,surplus,baseLoss,tariff,
    show a*(1/((N:ℝ)*Mk_val N))*tax N L v a =
      (a/Mk_val N*tax N L v a)/N by field_simp]
  apply le_of_mul_le_mul_left _ hN
  have h₂ : (N:ℝ)*(scale N L a/N) = scale N L a := mul_div_cancel₀ _ hN.ne'
  simp only [mul_add (N:ℝ),← mul_assoc (N:ℝ) (scale N L a/N),h₂,mul_div_cancel₀ _ hN.ne']
  linarith only [h₀]

end
end MaynardTaoAnalytic.Relative.Adapt

