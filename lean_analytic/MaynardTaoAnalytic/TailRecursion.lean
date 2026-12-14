module

public import MaynardTaoAnalytic.TailPrefix

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Propagation of the finite-append approximation. -/
variable {n h : ℕ} {b : Fin h → ℝ}

lemma step_arith {N D ε M q Y : ℝ}
    (hn : 0 ≤ N) (hd : 0 ≤ D) (hc : (N+1)*D ≤ 1) (hm : 1 ≤ M)
    (he : 0 ≤ ε) (hq : q ≤ 1) (hg : D*(q-loss ε M D N) ≤ Y) :
    q-(N+1)*Y ≤ ε + D + (1+(1/ε)^2)*(1-N*D) := by
  have hp : 0 ≤ 1-N*D := by linarith
  have hm0 : 0 < M := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ N+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hc)
  have hl : 0 ≤ loss ε M D N := by unfold loss;positivity
  have h₃ := mul_le_mul_of_nonneg_right hc hl
  unfold loss at *
  linarith [div_le_self hd hm]

theorem gap_step (hm : 1 ≤ Mk_val n) (hb : ∀ i,0 ≤ b i) (hb1 : ∀ i,b i ≤ 1)
    {t ε : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    gap n (Fin.snoc b t) ≤ gap n b + ε + cost n h +
      (1+(1/ε)^2) * (baseGap n + gap (n+1) b + 2*cost n h) := by
  obtain ⟨hd,hc⟩ := step_bound n hb
  have hc' : ((n:ℝ)+1)*step n b ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp hc
  have hm' : 1 ≤ total n b := hm.trans (prefix_Mk_le hb)
  have hy := step_arith (Nat.cast_nonneg _) hd hc' hm' hε.le
    (qThresh_le_one (by linarith : 0 ≤ total n b) ht1) (step_stability hm hb ht ht1 hε hε1)
  have hq := append_cost hm hb hb1 ht1
  have hz := mul_le_mul_of_nonneg_left (step_loss hm hb hb1) (by positivity : 0 ≤ 1+(1/ε)^2)
  have he : price n (Fin.snoc b t) = price n b + qThresh (Mk_val n) t := by
    rw [price,Fin.sum_univ_castSucc];simp [price]
  have hex : cost n h = (h:ℝ)/((n:ℝ)+1)+1/((n:ℝ)+1) := add_div _ _ _
  rw [gap,he,gap]
  change qThresh (total n b) t - ((n:ℝ)+1)*(total n (Fin.snoc b t) - total n b) ≤ _ at hy
  linarith only [hy,hq,hz,hc,hex]

open Topology
lemma baseGap_limit : Tendsto baseGap atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub pointwise_increment
  rw [sub_self] at h
  refine h.congr fun n => ?_
  simp only [baseGap,adjacentIncrement,Nat.cast_add,Nat.cast_one];ring

lemma cost_limit (h : ℕ) : Tendsto (fun n => cost n h) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))

end
end MaynardTaoAnalytic.Append

