module

public import RootNear

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A lower bound depending only on a scalar lower estimate for c. -/
variable {n m : ℕ} {L H h η R t y A r : ℝ} {U : Profile}

lemma scaled_spread (s : Scale n L h η) (w : Witness m H h η R U)
    (hd : L^2*debit η R U ≤ 1000*h^2) :
    L*(spread U-excess n) ≤ 2400*h^2 := by
  unfold debit at hd
  rw [excess,←s.base]
  linarith only [hd,variance_lower s w]

lemma small_debit (s : Scale n L h η) (w : Witness m H h η R U)
    (hd : L^2*debit η R U ≤ 1000*h^2) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    L*(sieveConstant-score (η^2) R U+η^2+2*t*η+2*t*loss η R L⁻¹ U) ≤ 15000*h^2 := by
  have hη : L*η ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ s.one (by decide : (6:ℕ) ≠ 0))
      s.small.1.le).trans_eq s.equality
  have hl : L*debit η R U ≤ 1000*h^2 := by
    refine le_trans ?_ hd
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ s.one (by decide : (2:ℕ) ≠ 0))
      (debit_nn w.sectors w.unit s.small.1 s.small.2)
  have hh : 1 ≤ h^2 := one_le_pow₀ (by linarith only [s.deep])
  have he : t*(L*η) ≤ 1 := (mul_le_mul_of_nonneg_left hη ht.le).trans
    (by simpa using ht')
  have hx := mul_le_mul_of_nonneg_left (cost_loss s w hd) ht.le
  have hv := mul_le_mul_of_nonneg_right ht' (sq_nonneg h)
  unfold debit at hl
  linarith only [hx,hv,hl,he,hη,hh,mul_nonneg s.pos.le s.small.1.le,
    mul_le_mul_of_nonneg_left (pow_le_of_le_one s.small.1.le s.small.2
      (by decide : (2:ℕ) ≠ 0)) s.pos.le]

theorem scaled_dual (s : Scale n L h η) (p : Support t y A r)
    (ht : t ≤ 1) (hr : 0 ≤ r) :
    A*face sieveConstant y A r ≤ 4*t^2*excess n+tail n := by
  obtain ⟨m,H,R,U,hm,_,hl,hx,hh,w⟩ := remote s
  have hd := debit_bound s w hm hl hx hh
  have hv := variance_test w.sectors w.unit s.small.1 s.small.2 (inv_pos.mpr s.pos)
    (perturb_scale s w) p hr
  have ha : A ≤ 1 := by linarith only [p.quadratic,sq_nonneg t]
  have ht₂ := pow_le_one₀ p.tpos.le ht (n:=2)
  have h₁ := mul_le_mul_of_nonneg_left hv s.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (scaled_spread s w hd) (sq_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_left (small_debit s w hd p.tpos ht) p.apos.le
  unfold face at h₁ ⊢
  rw [tail,←s.base,←s.amount]
  apply (mul_le_mul_iff_right₀ s.pos).mp
  have he := mul_div_cancel₀ (404000*h^3) s.pos.ne'
  have hm := pow_le_pow_right₀ (show 1 ≤ h by linarith only [s.deep]) (by decide : 2 ≤ 3)
  linarith only [h₁,h₂,h₃,hm,he,sq_nonneg h,mul_le_mul_of_nonneg_right ha (sq_nonneg h),
    mul_le_mul_of_nonneg_right ht₂ (sq_nonneg h)]

theorem beta_dual (p : Support t y A r) (ht : t ≤ 1) (hr : 0 ≤ r) :
    A*face sieveConstant y A r ≤ 4*t^2*beta := by
  have hc : Tendsto excess atTop (𝓝 beta) := coefficient_limit
  have hv := (hc.const_mul (4*t^2)).add tail_zero
  rw [add_zero] at hv
  exact ge_of_tendsto hv (scale_eventually.mono fun _ s => scaled_dual s p ht hr)

end
end XorOpenProblems.Ladder
