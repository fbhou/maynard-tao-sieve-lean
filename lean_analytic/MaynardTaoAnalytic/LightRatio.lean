module

public import MaynardTaoAnalytic.ConsecutiveUnits

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Lower bounds from nearly saturated unit increments.
The logarithmic argument is uniform down to arbitrarily small b. -/
open Finset
variable {m T D d N ε η b : ℝ}

lemma log_ratio_lower (hb : 0 < b) (hD : 0 < D) (hd : 0 < d)
    (h : log (D/d) ≤ T*(1/b-1)+2*ε) :
    (1-2*ε)*qThresh T b ≤ d/D := by
  have hp : exp (-(T*(1/b-1)+2*ε)) ≤ d/D := by
    rw [← Real.le_log_iff_exp_le (div_pos hd hD),show d/D = (D/d)⁻¹ by rw [inv_div],Real.log_inv]
    exact neg_le_neg h
  have hx : 1-2*ε ≤ exp (-(2*ε)) := by linarith [Real.add_one_le_exp (-(2*ε))]
  refine (mul_le_mul_of_nonneg_right hx (qThresh_nonneg T b)).trans ?_
  rw [qThresh,ite_eq_left hb,← exp_add,show -(2*ε)+ -T*(b⁻¹-1) = -(T*(1/b-1)+2*ε) by ring]
  exact hp

lemma unit_accuracy (ht : 1 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/8)
    (hnear : T*(1-N*D) ≤ ε) :
    1-ε ≤ N*D ∧ 1/2 ≤ N*D := by
  by_cases h : N*D ≤ 1
  · have hu := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)
    constructor <;>linarith
  constructor <;>linarith

lemma from_unit_ratio (hε : 0 < ε) (hε' : ε ≤ 1/8) (hD : 0 < D)
    (hnear : 1-ε ≤ N*D) (hq : (1-2*ε)*qThresh T b ≤ d/D) :
    (1-3*ε)*qThresh T b ≤ N*d := by
  have hn : 0 ≤ N := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ N*D) hD
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hD).mp hq) hn
  have h₂ := mul_le_mul_of_nonneg_right hnear
    (mul_nonneg (by linarith : 0 ≤ 1-2*ε) (qThresh_nonneg T b))
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg ε) (qThresh_nonneg T b)]

theorem tiny_increment_lower (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    ∃ η : ℝ,0 < η ∧ η ≤ 1 ∧ ∀ {k : ℕ} {a : Fin (k+1) → ℝ} {b m T D d : ℝ}
      (S : Finset (Fin (k+1))), (∀ i,0 < a i) → (∀ i ∈ S,a i = 1) → 0 < b →
      m = M_var a → T = M_var (Fin.snoc a 1) → D = inc a 1 →
      d = inc (Fin.snoc a 1) b → 1 ≤ m → D/m ≤ η →
      T*(1-((S.card:ℝ)+1)*D) ≤ η → qThresh T b ≤ η →
      (1-3*ε)*qThresh T b ≤ ((S.card:ℝ)+1)*d := by
  obtain ⟨δ,hδ,h⟩ := reappend hε
  let η := min ε (min δ 1) / 2
  have hη : 0 < η := by unfold η;positivity
  have h₁ : 2*η ≤ ε := by unfold η;linarith [min_le_left ε (min δ 1)]
  have h₂ : 2*η ≤ δ := by unfold η;linarith [(min_le_right ε (min δ 1)).trans (min_le_left _ _)]
  refine ⟨η,hη,by linarith,?_⟩
  intro k a b m T D d S ha hS hb hm ht hd hd' hm1 hsmall hnear hq
  have hD : 0 < D := hd.symm ▸ inc_pos ha zero_lt_one
  have hd0 : 0 < d := hd'.symm ▸ inc_pos (positive_snoc ha zero_lt_one) hb
  have he : D = T-m := by rw [hd,ht,hm];rfl
  have ht1 : 1 ≤ T := by linarith
  obtain ⟨hN,hN'⟩ := unit_accuracy ht1 hε hε' (hnear.trans (by linarith))
  apply from_unit_ratio hε hε' hD hN
  by_cases hdD : d/D ≤ δ
  · let r := excess T D (lastJ ha zero_lt_one)
    have hr := marked_excess ha S hS rfl ht hd hN'
    have hr0 : 0 ≤ r := by unfold r;rw [hd,ht];exact excess_pos _ _
    have hr' : T*r ≤ 2*η := by
      have hq' := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ T)
      unfold r;linarith
    have hu : r ≤ δ := by nlinarith
    have hs : M_var (Fin.snoc (Fin.snoc a 1) b) ≤ T+d := by rw [ht,hd',inc];linarith
    have hx := h ha zero_lt_one hb hm (by linarith) ht he hD hd0 hs (hsmall.trans (by linarith)) hdD hu
    rw [one_div_one,div_one] at hx
    apply log_ratio_lower hb hD hd0
    unfold r at hr';linarith
  exact (mul_le_of_le_one_left (qThresh_nonneg T b) (by linarith)).trans
    (hq.trans (by linarith))

end
end MaynardTaoAnalytic.Relative

