module

public import MaynardTaoAnalytic.BiasShift
public import MaynardTaoAnalytic.CriticalVariance

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform mean-square concentration over all coordinate subsets. -/
open Rates Topology Finset
variable {a B : ℝ}

theorem uniform_variance (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ},
      (∀ i,a ≤ u i) → (∀ i,u i ≤ B) → ∀ {t}, root u t →
      ∀ {f : L2Simplex (n+1)}, ‖f‖ = 1 → ∀ {q : ℝ}, A_u u f = q • f →
      M_var u - 1/sizeLog n ≤ q → ∀ S : Finset (Fin (n+1)),
      (∫ x in simplex (n+1),
        ((∑ i ∈ S,x i)-share u t S)^2*(f x)^2) ≤ C * remainder (sizeLog n) := by
  let b := a/B
  let H := 2/B
  let K := momentConstant H 2 + 1 + 2 * momentConstant H 1
  let D := 1/B
  let C := K/(b/2)^2
  have hb : 0 < b := div_pos ha hB
  have hH : 0 < H := by unfold H;positivity
  have hK : 0 < K := by
    have h₁ := momentConstant_pos hH.le 1
    have h₂ := momentConstant_pos hH.le 2
    unfold K;positivity
  have hC : 0 < C := by unfold C;positivity
  have hD : 0 < D := by unfold D;positivity
  have hA : 0 < meanConstant b := lt_of_lt_of_le (by norm_num) (mean_constant hb)
  refine ⟨varianceFactor (meanConstant b) D C,by unfold varianceFactor;positivity,?_⟩
  filter_upwards [uniform_window ha hB (limitSize H 2),
    sizeLog_top.eventually (eventually_ge_atTop (10^6:ℝ)), mean_bound hb] with n h hn hm
  intro u hl hu t ht f hf q he hq S
  let v := B⁻¹ • u
  let L := sizeLog n
  let r := remainder L
  have hL : 0 < L := by unfold L;linarith
  have hlg : 1 ≤ log L := (log_small hn).1
  have hr : 0 < r := div_pos (by linarith) hL
  have hi : 1/L ≤ r := div_le_div_of_nonneg_right hlg hL.le
  have hgap : M_var v-q/B ≤ D*r := by
    unfold v D
    rw [scaled_norm hB,← sub_div,one_div,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by unfold L at hi;linarith) hB.le
  obtain ⟨hw,hlo,htop⟩ := h hl hu hf he hq
  have hloc : localized v (q/B) (groupAxis S f) ≤ C*r^2 := by
    have hab : 0 < b/2*L := by positivity
    have hvl : b/2*L ≤ M_var v := hlo
    have hv := hab.trans_le hvl
    have hbudget : M_var v ^ 2 * localized v (q/B) (groupAxis S f) ≤ K :=
      sharp_localization hw htop S
    refine le_trans (b:=K/(M_var v)^2) ((le_div_iff₀ (by positivity : 0 < M_var v ^ 2)).mpr
      (by rw [mul_comm];exact hbudget)) ?_
    have hc : K/(b/2*L)^2 = C*(1/L)^2 := by unfold C;ring
    exact le_trans (div_le_div_of_nonneg_left hK.le (by positivity)
      (pow_le_pow_left₀ hab.le hvl 2)) (hc.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hi 2) hC.le))
  obtain ⟨h₁,h₂⟩ := scaled_interval hB hl hu
  have hh := variance_of_cost hf hw.eigen S hA.le hD.le hC.le hr.le hgap hloc
    (fun g => hm h₁ h₂ (scaled_root hB ht) g S)
  have hshare : share v (t/B) S = share u t S := by
    exact sum_congr rfl fun i _ => target_scale hB u t i
  rw [← groupAxis_variance,← hshare]
  exact hh

end
end MaynardTaoAnalytic.Moments

