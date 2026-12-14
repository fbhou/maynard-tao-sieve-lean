module

public import MaynardTaoAnalytic.TailLog

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Stability of the rounding inequality when the deletion at one
nearly attains its unit-coordinate ceiling. -/
open Set
variable {m T L b N J C u α : ℝ}

lemma gain_cost (hm : 0 < m) (ht : m < T) (hl : m < L) (hlt : L ≤ T)
    (hC : 0 ≤ C) (hj : 0 < J) (hjN : N*J ≤ T) (hn : N*(T-m) ≤ 1)
    (hd : J + (T-L)*C - ((T-L)*C*(T*(T-m))⁻¹-u)*J ≤ J/b) :
    m*u ≤ m*(b⁻¹-1)+C*(1-N*(T-m)) := by
  have ht0 := hm.trans ht
  have hp := sub_pos.mpr ht
  have hc : (T*(T-m))⁻¹*J - 1 ≤ (1-N*(T-m))*J/(T*(T-m)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hjN hp.le]
  have hz : (T-L)*m ≤ T*(T-m) :=
    (mul_le_mul (by linarith : T-L ≤ T-m) ht.le hm.le hp.le).trans_eq (mul_comm _ _)
  have hq : (T-L)*m * ((1-N*(T-m))*J/(T*(T-m))) ≤ (1-N*(T-m))*J := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hz (mul_nonneg (sub_nonneg.mpr hn) hj.le)).trans_eq
      (mul_comm _ _)
  have hc' := (mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr hlt) hm.le)).trans hq
  apply le_of_mul_le_mul_right _ hj
  rw [div_eq_mul_inv] at hd
  linarith only [mul_le_mul_of_nonneg_left hd hm.le,mul_le_mul_of_nonneg_left hc' hC]

lemma q_from_log (hm : 0 < m) (hb : 0 < b) (hb1 : b ≤ 1) (ha : 0 < α)
    (hu : 0 ≤ u) (hl : -log α ≤ m*(b⁻¹-1)+u) :
    qThresh m b ≤ α + u := by
  have h₁ : qThresh m b * (1-u) ≤ α := by
      refine (mul_le_mul_of_nonneg_left (show 1-u ≤ exp (-u) by linarith [Real.add_one_le_exp (-u)])
        (qThresh_nonneg _ _)).trans ?_
      rw [qThresh,ite_eq_left hb,← Real.exp_add,← Real.le_log_iff_exp_le ha]
      linarith
  nlinarith [qThresh_le_one hm.le hb1]

lemma tilt_cost {n : ℕ} {a : Fin n → ℝ} {f : L2Simplex (n+1)}
    (ha : ∀ i,0 ≤ a i) (hm : m = M_var_any a) (hm0 : 0 < m)
    (ht : m < T) (he : A_u (Fin.snoc a 1) f = T • f) (hf : ‖f‖ = 1)
    (hj : 0 < J_func (Fin.last n) f) (hjN : N * J_func (Fin.last n) f ≤ T)
    (hn : N*(T-m) ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (ha0 : 0 < α) (ha1 : α ≤ 1)
    (hl : L = m+α*(T-m)) (hu : M_var (Fin.snoc a b) ≤ L) :
    qThresh m b ≤ α + ((T-m)/m + (1/α)^2*(1-N*(T-m))) := by
  have hlm : m < L := by rw [hl]; linarith [mul_pos ha0 (sub_pos.mpr ht)]
  have hlt : L ≤ T := by rw [hl]; nlinarith
  have hw : Nice (tilt T m L) := (nice_den _ _).over hm0.le hlm
  have hz := dual_loss ha hm ht he hf hb hu hlt hw (fun _ h => tilt_le hm0.le ht ha0 ha1 hl h)
  rw [tilt_integral hm0 ht hlm] at hz
  have hg := gain_cost hm0 ht hlm hlt (sq_nonneg _) hj hjN hn hz
  have hnn := sub_nonneg.mpr hn
  have hd := sub_pos.mpr ht
  apply q_from_log hm0 hb hb1 ha0 (by positivity)
  linarith [tilt_log hm0 ht ha0 hl]

end
end MaynardTaoAnalytic.Append

