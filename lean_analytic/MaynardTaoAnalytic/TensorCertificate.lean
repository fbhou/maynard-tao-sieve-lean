module

public import MaynardTaoAnalytic.RowTransfer

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Soundness of the integer checks. Each row implies simultaneous
bounds for the previous norm and the current second eigenvalue. -/
open Set Low
namespace Row
variable {s : Row} {k : ℕ}

lemma Signs.scalar_int (h : Signs s) : IntegrableOn s.data.scalar I := by
  apply ContinuousOn.integrableOn_Icc
  have hs : Continuous s.data.ψ := s.ψ.cont
  exact ContinuousOn.div ((hs.continuousOn.pow 2).mul (by fun_prop))
    (by unfold Data.V Data.pot;fun_prop) (fun _ hx => (h.pot_pos hx).ne')

lemma transfer_integral (h : Signs s) (he : s.upper.barrier (fixed s.σ) k = true)
    (hc : s.fourth.nonneg k = true) :
    total1 s.data.scalar ≤ total1 (s.ψ^2*s.bound).ev := by
  refine setIntegral_mono_on h.scalar_int
    ((s.ψ^2*s.bound).cont.continuousOn.integrableOn_Icc) measurableSet_Icc (fun x hx => ?_)
  have hh := RP.le hc hx
  rw [RP.ev_mul,upper_eval] at hh
  have hz := (upper_exp he hx).trans hh
  rw [RP.ev_mul,RP.ev_pow]
  change s.ψ.ev x ^ 2 * exp (s.data.σ*x) / s.data.V x ≤ _
  rw [div_le_iff₀ (h.pot_pos hx),mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

lemma transfer_fourth (h : Signs s) (he : s.upper.barrier (fixed s.σ) k = true)
    (hc : s.fourth.nonneg k = true) (hl : s.last.nonneg 0 = true) :
    s.data.p*exp s.data.σ*total1 s.data.scalar ≤ s.data.m*s.data.T := by
  have hx : (1:ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  have hp := upper_exp he hx
  rw [mul_one] at hp
  have hz := RP.le hl hx
  rw [RP.ev_mul,RP.ev_mul,RP.ev_mul,RP.ev_int,Int.cast_natCast,RP.atOne_val,RP.average_val,
    fixed_val,fixed_val] at hz
  have h₁ : 0 ≤ total1 s.data.scalar := by
    exact setIntegral_nonneg measurableSet_Icc fun _ hy =>
      div_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) (h.pot_pos hy).le
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp h.ppos.le)
    (transfer_integral h he hc) h₁ (mul_nonneg h.ppos.le ((exp_pos _).le.trans hp))) hz

theorem checked (h : s.check k = true) : s.data.Valid := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,hup⟩,hlo⟩,hH⟩,he⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,hl⟩ := h
  have hz := signs hs
  exact ⟨hz.ppos,hz.tpos,hz.sig,hz.apos,hz.mpos,hz.bge,hz.cpos,
    ⟨s.ψ.cont.measurable,s.ψ.cont.continuousOn⟩,fun _ => transfer_first hz hlo hH he h₁,
    fun _ => transfer_second hz hlo h₂,fun _ => transfer_third hz hlo h₃,
    transfer_fourth hz hup h₄ hl⟩

theorem apply_row {n : ℕ} (h : s.check k = true) (hp : s.p = n+1) :
    Mk_val (n+2) ≤ 1+real s.T ∧ Gap.second (n+1) ≤ 1+real s.T :=
  (checked h).comparison (by rw [data,hp])

end Row

end
end MaynardTaoAnalytic.Certificate

