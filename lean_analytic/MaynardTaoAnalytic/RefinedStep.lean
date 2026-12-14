module

public import MaynardTaoAnalytic.RefinedBudget

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sharp second-difference estimate via the tapered trial. -/
open Set Topology
variable {n : ℕ} {α k N T m C : ℝ}

lemma Ground.symm_L2 (u : Ground n) (σ : Equiv.Perm (Fin (n+1))) : permL2 σ u.v = u.v := by
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ u.v,u.ae,(permL2_measurePreserving σ).quasiMeasurePreserving.ae
    u.ae] with x h₁ h₂ h₃
  rw [h₁,h₃,u.symm,h₂]

lemma Ground.marginal_estimate (u : Ground (n+1)) (hN : N = ((n+2:ℕ):ℝ))
    (hT : T = Mk_val (n+2)) (hm : m = Mk_val (n+1)) (hk : 0 < k) (ha : 0 < α)
    (he : 1/(N*(T-m))-1 ≤ α^2/k) (hcut : k/(N*T) ≤ 1) :
    lowerGain k α ≤ N*T*J_func 0 (u.trimmed (N*T) k) := by
  have hn : 0 < N := by rw [hN];positivity
  have hm0 : 0 ≤ m := by rw [hm];exact M_var_nonneg _
  have ht : m < T := by rw [hm,hT];exact Mk_val_strict_mono (Nat.lt_succ_self _)
  have ht0 := hm0.trans_lt ht
  have hd : T-m ≤ 1/N := by rw [hm,hT,hN];exact Mk_val_increment_le_inv (n+1)
  have hv : A_u (fun _ => 1) u.v = T • u.v := hT.symm ▸ u.eig
  have h₁ := section_L2 hv u.unit u.symm_L2 hm hm0 ht 0
  rw [← hN] at h₁
  have h₂ := u.trim_bound hn ht0 hm0 ht hd hk ha hcut
  rw [symmetric_energy hv u.unit u.symm_L2,← hN] at h₂
  exact marginal_gain hn ht0 hk ha (h₁.trans he) h₂

theorem refined_step (hN : N = ((n+2:ℕ):ℝ)) (hT : T = Mk_val (n+2))
    (hk : 0 < k) (ha : 0 < α) (ha1 : α ≤ 1)
    (hC : 0 < C) (hc : factor α ^ 2 * (1+α)*(1+4*α) < 2*C*lowerGain k α)
    (hE : 1/(N*(T-Mk_val (n+1)))-1 ≤ α^2/k)
    (ht : (2*k)/T ≤ α^2) (hbt : 1 ≤ α*(N*T)) :
    N^2 * (adjacentIncrement n - adjacentIncrement (n+1)) ≤ C := by
  obtain ⟨u⟩ := ground_exists (n+1)
  have hn : 1 ≤ N := by rw [hN];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn0 : 0 < N := by linarith
  have ht0 : 0 < T := by
    rw [hT]
    exact (M_var_nonneg _).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  let δ := 2*(k/(N*T))
  let A := 1+α+δ
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have h₁ : N*δ ≤ α^2 := by
    rw [show N*δ = (2*k)/T by unfold δ; field_simp];exact ht
  have h₂ : δ ≤ α^2 := (le_mul_of_one_le_left hδ hn).trans h₁
  have h₃ := h₁.trans (show α^2 ≤ α by nlinarith)
  have h₄ : δ ≤ α := by nlinarith
  have hd : δ ≤ 1 := h₄.trans ha1
  have hu : 1+α+δ ≤ 3 := by linarith
  have hlim := u.marginal_estimate hN hT rfl hk ha hE (by unfold δ at hd;linarith)
  let w := taper (N*T)
  let v := D w 0 δ (u.thin A)
  let d := Mk_val (n+3)-T
  have hd0 : 0 ≤ d := sub_nonneg.mpr (hT.trans_le (Mk_val_strict_mono (Nat.lt_succ_self _)).le)
  have hnd : N*d ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hn0]
    unfold d;rw [hT,hN]
    exact (Mk_val_increment_le_inv (n+2)).trans (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ _)))
  have hp : α * (J_func 0 (u.trimmed (N*T) k)/(factor α)^2) ≤ pair v (R v) := by
    refine u.taper_contraction ha ha1 (by positivity) hk.le rfl ?_ hu
    rw [← hN]; exact h₃
  have hh := u.thin_norm (by unfold A;linarith : 1 ≤ A) hu
  have hr := u.thin_radius A
  rw [hh] at hr
  have htop : Top T (u.thin A) := by rw [hT];exact u.thin_top _
  have hs := weighted_sectors w (u.thin_good A) hh (u.thin_pos A) hr htop hδ hd
    (v:=v) (fun i => u.thin_symm w i δ A) hd0 (by unfold d;ring)
  have hN' : ((n+1:ℕ):ℝ)+1 = N := by rw [hN];push_cast;ring
  rw [hN'] at hs
  have hmass : w.mass δ + N*T*w.first δ ≤ (1/2)/(N*T) := by
    rw [show δ = (2*k)/(N*T) by unfold δ;ring]
    exact (taper_mass (by positivity : 0 < N*T) (by positivity : 0 ≤ 2*k)).trans_le
      (div_le_div_of_nonneg_right (gain_half _) (by positivity))
  have hm₀ : 0 ≤ w.mass δ := integral_nonneg fun _ => sq_nonneg _
  have hm₁ : 0 ≤ w.first δ := setIntegral_nonneg measurableSet_Icc fun _ h =>
    mul_nonneg h.1 (sq_nonneg _)
  have h := sector_budget hn0 ht0 ha hδ h₂ h₄ h₃ hnd hd0 hbt hm₀ hm₁ hmass hs
  rw [show adjacentIncrement n - adjacentIncrement (n+1) = T-Mk_val (n+1)-d by
    unfold adjacentIncrement d;rw [hT]]
  exact combine_budget hn0 ht0 ha hC hc hlim hp h

end
end MaynardTaoAnalytic.Fock
