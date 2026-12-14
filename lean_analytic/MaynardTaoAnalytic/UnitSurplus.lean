module

public import MaynardTaoAnalytic.RelativeAsymptotics

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A one-sided saturation test. The smallness hypothesis
concerns the difference between the unit energy share and the
unit decrement, rather than either quantity separately. -/
open Set
variable {n : ℕ} {a : Fin (n+1) → ℝ} {u b ε δ : ℝ}

lemma threshold_increase (ha : ∀ i,0 < a i) (hu : 0 < u) (h : u ≤ b) :
    inc a u*qThresh (M_var a) b ≤ inc a b*qThresh (M_var a) u := by
  have hb := hu.trans_le h
  have hi := logGain_mono ha zero_lt_one hu hb h
  rw [logGain,logGain,div_one,div_one] at hi
  have he : Real.log (inc a u)+ -M_var a*(b⁻¹-1) ≤ Real.log (inc a b)+ -M_var a*(u⁻¹-1) := by
    simp only [one_div] at hi;linarith only [hi]
  have hh := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_add,Real.exp_log (inc_pos ha hu),Real.exp_log (inc_pos ha hb)] at hh
  rwa [qThresh,qThresh,ite_eq_left hb,ite_eq_left hu]

lemma propagate {N d : ℝ} (ha : ∀ i,0 < a i) (hu : 0 < u) (h : u ≤ b)
    (hn : 0 ≤ N) (hl : d*qThresh (M_var a) u ≤ N*inc a u) :
    d*qThresh (M_var a) b ≤ N*inc a b := by
  have hq : 0 < qThresh (M_var a) u := by rw [qThresh,ite_eq_left hu];exact Real.exp_pos _
  apply le_of_mul_le_mul_right _ hq
  linarith only [mul_le_mul_of_nonneg_left (threshold_increase ha hu h) hn,
    mul_le_mul_of_nonneg_right hl (qThresh_nonneg (M_var a) b)]

def Step (ε δ N J m T : ℝ) (D : ℝ → ℝ) :=
  1 ≤ m → 1/m ≤ δ → 1-ε ≤ N*(T-m) →
  T*(N*J/T-N*(T-m)) ≤ δ →
    ∀ b : ℝ,0 < b → (1-3*ε)*qThresh T b ≤ N*D b

def Uniform (ε δ : ℝ) :=
  ∀ {k : ℕ} {v : Fin (k+1) → ℝ} (hv : ∀ i,0 < v i) {N : ℝ},
    1 ≤ N → N*inc v 1 ≤ 1 →
    Step ε δ N (lastJ hv zero_lt_one) (M_var v) (M_var (Fin.snoc v 1)) (inc (Fin.snoc v 1))

lemma energy_gap {N J D T : ℝ} (ht : 1 ≤ T) (hd : 1/2 ≤ N*D)
    (he : 0 ≤ excess T D J) (hh : T*(N*J/T-N*D) ≤ ε) :
    excess T D J ≤ 2*ε ∧ T*excess T D J ≤ 2*ε := by
  have ht' : 0 < T := by linarith
  have hd' : D ≠ 0 := by intro e;rw [e,mul_zero] at hd;linarith
  have hv : N*D*excess T D J = N*J/T-N*D := by
    rw [excess];field_simp
  have hu : T*excess T D J ≤ 2*ε := by
    rw [← hv] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hd (mul_nonneg ht'.le he)]
  exact ⟨by linarith only [hu,mul_le_mul_of_nonneg_right ht he],hu⟩

theorem choose_step (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    ∃ δ : ℝ,0 < δ ∧ δ ≤ ε ∧ Uniform ε δ := by
  obtain ⟨r,hr,hs⟩ := reappend hε
  let δ := min ε r/2
  have hp : 0 < δ := by unfold δ;positivity
  have h₁ : 2*δ ≤ ε := by unfold δ;linarith only [min_le_left ε r]
  have h₂ : 2*δ ≤ r := by unfold δ;linarith only [min_le_right ε r]
  refine ⟨δ,hp,by linarith,?_⟩
  intro k v hv N hn hc hm hm' hd hj b hb
  let T := M_var (Fin.snoc v 1)
  let D := inc v 1
  let u := min b (1/2)
  have hu : 0 < u := lt_min hb (by norm_num)
  have hi : 0 < D := inc_pos hv zero_lt_one
  have ht : 1 ≤ T := hm.trans (sub_pos.mp hi).le
  have hlo : 1/2 ≤ N*D := by change 1-ε ≤ N*D at hd;linarith
  have hd1 : D ≤ 1 := by
    change N*D ≤ 1 at hc
    linarith only [hc,mul_le_mul_of_nonneg_right hn hi.le]
  have hq : qThresh T u ≤ r := by
    have ht' : 0 < T := by linarith
    have hw : 2 ≤ u⁻¹ := (le_inv_comm₀ (by norm_num : (0:ℝ)<2) hu).mpr
      (by simpa only [one_div,u] using (min_le_right b (1/2:ℝ)))
    have hz : 1/T ≤ δ := (one_div_le_one_div_of_le (by linarith : 0 < M_var v)
      (sub_pos.mp hi).le).trans hm'
    rw [qThresh,ite_eq_left hu]
    refine le_trans ?_ (hz.trans (by linarith : δ ≤ r))
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le ht'
      (by linarith only [Real.add_one_le_exp (T*(u⁻¹-1)),mul_le_mul_of_nonneg_left hw ht'.le])
  have he := energy_gap (D:=D) ht hlo (excess_pos hv zero_lt_one) hj
  have hv' := positive_snoc hv zero_lt_one
  refine propagate hv' hu (min_le_left _ _) (by linarith : 0 ≤ N) ?_
  let d := inc (Fin.snoc v 1) u
  have hd' : 0 < d := inc_pos hv' hu
  refine from_unit_ratio hε hε' hi hd ?_
  by_cases h : d/D ≤ r
  · have hdm : D/M_var v ≤ r :=
      (div_le_div_of_nonneg_right hd1 (by linarith)).trans (hm'.trans (by linarith))
    have hx := hs hv zero_lt_one hu rfl (by linarith) (show T = _ by rfl) (show D = _ by rfl)
      hi hd' (show M_var (Fin.snoc (Fin.snoc v 1) u) ≤ T+d by unfold d T inc;linarith)
      hdm h (he.1.trans h₂)
    rw [one_div_one,div_one] at hx
    exact log_ratio_lower hu hi hd' (by linarith only [hx,he.2,h₁])
  exact (mul_le_of_le_one_left (qThresh_nonneg T u) (by linarith : 1-2*ε ≤ 1)).trans
    (hq.trans (le_of_not_ge h))

end
end MaynardTaoAnalytic.Relative.Adapt

