module

public import MaynardTaoAnalytic.FockContraction
public import MaynardTaoAnalytic.IncrementLimits

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Passage from the two neighboring sectors to a one-sided
second-difference bound on the unweighted sieve constants. -/
open Topology

private lemma step_arithmetic {N T E δ d x P : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hE : 1 ≤ E) (hδ : 0 < δ) (hsmall : N*δ ≤ 1) (he : N*T*δ = E)
    (hd : N*d ≤ 1) (hp : 1/(N*T)/4 ≤ P)
    (h : N*x*P ≤ 8*(2*δ)*d+2*T*(2*δ)^2+N*4*(2*δ)^2*d) :
    x ≤ 160*E^2/N^2 := by
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hx' := lt_of_not_ge hx
  have h₁ : N*x*(1/(N*T)/4) ≤ 16*δ*d + 8*T*δ^2 + 16*δ^2 := by
    linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ N*x),
      mul_le_mul_of_nonneg_left hd (sq_nonneg δ)]
  have h₂ : N^2*x*(1/(N*T)/4) ≤ 40*E*δ := by
    have h₃ := mul_le_mul_of_nonneg_left hd hδ.le
    have h₄ := mul_le_mul_of_nonneg_left hsmall hδ.le
    have h₅ := mul_le_mul_of_nonneg_right hE hδ.le
    linarith [mul_le_mul_of_nonneg_left h₁ hN.le,congrArg (δ * ·) he]
  rw [show 1 / (N*T) /4 = 1/(4*N*T) by ring,← mul_div_assoc,div_le_iff₀ (by positivity)] at h₂
  rw [le_div_iff₀ (by positivity)]
  linarith [congrArg (E * ·) he]

theorem sector_step (n : ℕ) (hT : 256 ≤ Mk_val (n+1))
    (hbig : 2*exp 42 ≤ Mk_val (n+1)) (hlog : 42 ≤ log ((n+1:ℕ):ℝ)) :
    Mk_val (n+1)-Mk_val n - (Mk_val (n+2)-Mk_val (n+1)) ≤
      160*exp 42^2 / ((n+1:ℕ):ℝ)^2 := by
  obtain ⟨u⟩ := ground_exists n
  let N := ((n+1:ℕ):ℝ)
  let T := Mk_val (n+1)
  let δ := exp 42 / (N*T)
  let d := Mk_val (n+2)-T
  have hn : 1 ≤ N := by unfold N; push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn' : 0 < N := by linarith
  have ht : 0 < T := by unfold T;linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hd0 : 0 ≤ d := sub_nonneg.mpr (Mk_val_strict_mono (Nat.lt_succ_self _)).le
  have hd : N*d ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hn']
    exact (Mk_val_increment_le_inv (n+1)).trans (one_div_le_one_div_of_le hn'
      (Nat.cast_le.mpr (Nat.le_succ _)))
  have he : N*T*δ = exp 42 := mul_div_cancel₀ _ (by positivity)
  have hsmall : N*δ ≤ 1/2 := by
    change 2*exp 42 ≤ T at hbig
    apply le_of_mul_le_mul_left _ ht
    linarith
  have hδ' : δ ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_right hn hδ.le]
  let w := D flat 0 (2*δ) u.lift
  have hw : 1/(N*T)/4 ≤ pair w (R w) := u.contraction_bound rfl hT hlog rfl
    (by linarith : N*δ ≤ 1) hδ'
  have hh := neighboring_sectors u.lift_good u.lift_norm u.lift_pos u.lift_top
    (by positivity : 0 ≤ 2*δ) (by linarith) ht.le (w:=w) (fun i => u.D_symm flat i (2*δ)) hd0
    (by unfold d T;ring)
  refine step_arithmetic hn' ht (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 42))
    hδ (by linarith) he hd hw ?_
  simpa only [N,T,d,w,Nat.cast_succ] using hh

theorem one_step_eventually :
    ∀ᶠ n : ℕ in atTop, adjacentIncrement n - adjacentIncrement (n+1) ≤
      160*exp 42^2/((n:ℝ)+2)^2 := by
  have hl := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  have ht : Tendsto (fun n => Mk_val (n+2)) atTop atTop := by
    refine (hl.atTop_add (sieveConstant_spec.2.1.comp (tendsto_add_atTop_nat 2))).congr fun n => ?_
    simp only [Function.comp_apply];ring
  filter_upwards [ht.eventually (eventually_ge_atTop 256),
    ht.eventually (eventually_ge_atTop (2*exp 42)),hl.eventually (eventually_ge_atTop 42)]
    with n h₁ h₂ h₃
  have he := sector_step (n+1) h₁ h₂ h₃
  rw [show ((n+1+1:ℕ):ℝ) = n+2 by push_cast;ring] at he
  exact he

theorem step_constant : 1 ≤ 160*exp 42^2 := by
  have h : 1 ≤ exp 42 := one_le_exp_iff.mpr (by norm_num)
  nlinarith

end
end MaynardTaoAnalytic.Fock
