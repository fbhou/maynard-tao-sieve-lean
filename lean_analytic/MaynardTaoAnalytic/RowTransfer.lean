module

public import MaynardTaoAnalytic.CertificateData

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The exact scalar tests on one row imply pointwise bounds for
the original, nonpolynomial expressions. -/
open Set Low
namespace Row

structure Signs (s : Row) : Prop where
  ppos : 0 < s.data.p
  tpos : 0 < s.data.T
  sig : 0 ≤ s.data.σ
  rpos : 0 ≤ s.data.r
  qge : s.data.r ≤ s.data.q
  apos : 0 < s.data.A
  cpos : 0 ≤ s.data.C
  bge : s.data.C ≤ s.data.B
  mpos : 0 < s.data.m

variable {s : Row} {k : ℕ} {x : ℝ}

lemma signs (h : s.constants = true) : Signs s := by
  simp only [constants,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,ht⟩,hs⟩,hr⟩,hq⟩,ha⟩,hc⟩,hb⟩,hm⟩ := h
  constructor <;> simp only [data,real,scale] <;> first | positivity | gcongr

lemma Signs.diag_lower (h : Signs s) (hx : x ∈ I) : 1/2 ≤ s.data.d x := by
  unfold Data.d
  have he := mul_nonneg h.tpos.le (add_nonneg (sub_nonneg.mpr h.qge) (mul_nonneg h.rpos hx.1))
  linarith

lemma Signs.shift_nonneg (h : Signs s) (hx : x ∈ I) :
    0 ≤ s.data.B*x-s.data.C*x^2 := by
  have ht : x^2 ≤ x := by nlinarith [hx.1,hx.2]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht h.cpos).trans
    (mul_le_mul_of_nonneg_right h.bge hx.1))

lemma Signs.pot_pos (h : Signs s) (hx : x ∈ I) :
    0 < s.data.V x := add_pos_of_pos_of_nonneg h.apos
      (mul_nonneg h.ppos.le (h.shift_nonneg hx))

lemma diag_eval (s : Row) (x : ℝ) : s.diag.ev x = s.data.d x := by
  simp only [diag,RP.ev_add,RP.ev_mul,RP.ev_sub,RP.ev_one,RP.ev_X,fixed_val,Data.d,data]

lemma upper_eval (s : Row) (x : ℝ) : s.potential.ev x = s.data.V x := by
  simp only [potential,RP.ev_mul,RP.ev_add,RP.ev_int,Int.cast_natCast,RP.ev_sub,RP.ev_pow,RP.ev_X,
    fixed_val,Data.V,Data.pot,data]

lemma linear_eval (s : Row) (x : ℝ) :
    s.linear.ev x = s.data.A+s.data.B*x := by
  simp only [linear,RP.ev_mul,RP.ev_add,RP.ev_X,fixed_val,data]

lemma lower_exp (h : s.lower.barrier (-fixed s.σ) k = true) (hx : x ∈ I) :
    exp (-(s.data.σ*x)) ≤ s.lower.ev x := by
  rw [← neg_mul]
  exact RP.majorant (s:= -s.data.σ) (fun t => by rw [RP.ev_neg,fixed_val];rfl) h _ hx

lemma upper_exp (h : s.upper.barrier (fixed s.σ) k = true) (hx : x ∈ I) :
    exp (s.data.σ*x) ≤ s.upper.ev x :=
  RP.majorant (s:=s.data.σ) (fixed_val _) h _ hx

lemma transfer_first (h : Signs s) (he : s.lower.barrier (-fixed s.σ) k = true)
    (h₀ : (s.H-1).nonneg k = true) (hg : Family.equation s.diag s.ψ s.H s.G = true)
    (hc : s.first.nonneg k = true) (hx : x ∈ I) :
    Covers (s.data.d x) (s.data.m*exp (-(s.data.σ*x))) (dil s.ψ.ev x) := by
  have hd := h.diag_lower hx
  rw [← diag_eval] at hd ⊢
  apply Family.covers h₀ hg (m:=fixed s.m*s.lower) hc hx hd (mul_pos h.mpos (exp_pos _))
  rw [RP.ev_mul,fixed_val]
  exact mul_le_mul_of_nonneg_left (lower_exp he hx) h.mpos.le

lemma transfer_second (h : Signs s) (he : s.lower.barrier (-fixed s.σ) k = true)
    (hc : s.second.nonneg k = true) (hx : x ∈ I) :
    s.data.A+s.data.B*x ≤ exp (s.data.σ*x)*(1-s.data.q*x+s.data.r*x^2) := by
  have hp := RP.le hc hx
  rw [RP.ev_mul,linear_eval,RP.ev_add,RP.ev_sub,RP.ev_one,RP.ev_mul,RP.ev_mul,RP.ev_pow,
    RP.ev_X,fixed_val,fixed_val] at hp
  have hl := mul_le_mul_of_nonneg_right (lower_exp he hx)
    (add_nonneg h.apos.le (mul_nonneg (h.cpos.trans h.bge) hx.1))
  have hq := hl.trans hp
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hq
  exact hq

lemma transfer_third (h : Signs s) (he : s.lower.barrier (-fixed s.σ) k = true)
    (hc : s.third.nonneg k = true) (hx : x ∈ I) :
    s.data.A+s.data.B*x-s.data.C*x^2 ≤ exp (s.data.σ*x)*(1-s.data.q*x) := by
  have hp := RP.le hc hx
  rw [RP.ev_mul,RP.ev_sub,linear_eval,RP.ev_mul,RP.ev_pow,RP.ev_X,fixed_val,RP.ev_sub,
    RP.ev_one,RP.ev_mul,RP.ev_X,fixed_val] at hp
  have ha : 0 ≤ s.data.A+s.data.B*x-s.data.C*x^2 := by linarith [h.apos,h.shift_nonneg hx]
  have hl := (mul_le_mul_of_nonneg_right (lower_exp he hx) ha).trans hp
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hl
  exact hl

end Row

end
end MaynardTaoAnalytic.Certificate

