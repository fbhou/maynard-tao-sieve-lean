module

public import MaynardTaoAnalytic.TailRecursion

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Paper IV. The uniform statement quantifies over the full closed
cube of weights after choosing a single dimension threshold. -/
open Topology

theorem gap_small (h : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ b : Fin h → ℝ,(∀ i,0 ≤ b i) → (∀ i,b i ≤ 1) → gap n b ≤ ε := by
  induction h generalizing ε with
  | zero =>
    filter_upwards with n b hb hb1
    have he : b = fun _ => 0 := funext fun i => i.elim0
    rw [gap,price,total,list,he,M_var_any_append_zero (fun _ => zero_le_one),M_var_any_ones]
    simpa using hε.le
  | succ h ih =>
    let r := min 1 (ε/2)
    let C := 1+(1/r)^2
    let δ := ε / (4*(2+4*C))
    have hr : 0 < r := lt_min zero_lt_one (by positivity)
    have hC : 0 < C := by unfold C;positivity
    have hδ : 0 < δ := by unfold δ;positivity
    have hx : δ+r+δ+C*(δ+δ+2*δ) ≤ ε := by
      have he : δ*(4*(2+4*C)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [he,show r ≤ ε/2 from min_le_right _ _,hε]
    have hg := ih δ hδ
    filter_upwards [hg,(tendsto_add_atTop_nat 1).eventually hg,
      Mk_val_tendsto_atTop.eventually (eventually_ge_atTop 1),
      baseGap_limit.eventually (Iio_mem_nhds hδ),(cost_limit h).eventually (Iio_mem_nhds hδ)]
      with n hn hn' hm h₁ h₂ b hb hb1
    let v := fun i : Fin h => b i.castSucc
    let t := b (Fin.last h)
    have hv : ∀ i,0 ≤ v i := fun i => hb _
    have hv1 : ∀ i,v i ≤ 1 := fun i => hb1 _
    have he : b = Fin.snoc v t := by ext i;refine Fin.lastCases ?_ ?_ i <;> simp [t,v]
    rw [he]
    refine (gap_step hm hv hv1 (hb (Fin.last h)) (hb1 _) hr (min_le_left _ _)).trans (le_trans ?_ hx)
    change baseGap n < δ at h₁
    change cost n h < δ at h₂
    exact add_le_add (add_le_add (add_le_add (hn v hv hv1) le_rfl) h₂.le)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁.le (hn' v hv hv1))
        (mul_le_mul_of_nonneg_left h₂.le (by norm_num))) hC.le)

theorem uniform_finite_append (h : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ b : Fin h → ℝ,(∀ i,0 ≤ b i) → (∀ i,b i ≤ 1) →
      |(n:ℝ)*(M_var_any (Fin.append (fun _ : Fin n => (1:ℝ)) b)-Mk_val n) -
        ∑ i,qThresh (Mk_val n) (b i)| ≤ ε := by
  have hδ : 0 < ε/2 := by positivity
  filter_upwards [gap_small h _ hδ,(cost_limit h).eventually (Iio_mem_nhds hδ)]
    with n hg hc b hb hb1
  have h₁ := hg b hb hb1
  have h₂ := gap_nonneg n hb hb1
  obtain ⟨h₃,h₄⟩ := total_bound n hb hb1
  change cost n h < ε/2 at hc
  have h₅ : total n b - Mk_val n ≤ cost n h :=
    h₄.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  change |(n:ℝ)*(total n b-Mk_val n) - price n b| ≤ ε
  unfold gap at *
  rw [abs_le]
  constructor <;>linarith

theorem finite_offsets {h : ℕ} (x : Fin h → ℝ) (hx : ∀ i,0 ≤ x i) :
    Tendsto (fun n : ℕ => (n:ℝ)*(M_var_any (Fin.append (fun _ : Fin n => (1:ℝ))
      (fun i => (1+x i/Mk_val n)⁻¹))-Mk_val n)) atTop (𝓝 (∑ i,exp (-x i))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform_finite_append h (ε/2) (by positivity),
    Mk_val_tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn hm
  let b := fun i => (1+x i/Mk_val n)⁻¹
  have h₁ (i) : 1 ≤ 1+x i/Mk_val n := le_add_of_nonneg_right (div_nonneg (hx i) hm.le)
  have hp (i) : 0 < b i := inv_pos.mpr (zero_lt_one.trans_le (h₁ i))
  have hq (i) : qThresh (Mk_val n) (b i) = exp (-x i) := by
    rw [qThresh,ite_eq_left (hp i)]
    unfold b
    rw [inv_inv,add_sub_cancel_left]
    congr 1;field_simp
  have hh := hn b (fun i => (hp i).le) (fun i => inv_le_one_of_one_le₀ (h₁ i))
  simp only [hq] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt (by linarith)

end
end MaynardTaoAnalytic.Append

