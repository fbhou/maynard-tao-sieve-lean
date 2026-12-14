module

public import MaynardTaoAnalytic.TailGain

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite-dimensional converse to exponential rounding. The
test error depends on the unit deletion only, even for very small b. -/
open Set Finset
variable {n : ℕ} {a : Fin (n+1) → ℝ} {m T b ε : ℝ}

lemma unit_budget {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    (j : Fin (n+2)) (hj : u j = 1) (S : Finset (Fin (n+2))) (hS : ∀ i ∈ S,u i = 1) :
    (S.card : ℝ) * J_func j (Fhat hu) ≤ M_var u := by
  have hf := Fhat_spec hu
  have he : ∀ i ∈ S, u i * J_func i (Fhat hu) = J_func j (Fhat hu) := by
    intro i hi
    have hp : u ∘ Equiv.swap j i = u := by
      ext l
      by_cases hl : l = i
      · simp [hl,hj,hS i hi]
      by_cases hl' : l = j
      · simp [hl',hj,hS i hi]
      simp [Equiv.swap_apply_of_ne_of_ne hl' hl]
    have hv := maximizer_perm_invariant hu hp (by
      intro h;have hh := hf.1;rw [h,norm_zero] at hh;linarith) hf.2.1 hf.2.2
    have h := J_func_permL2 i (Equiv.swap j i) (Fhat hu)
    rw [hv,Equiv.symm_swap,Equiv.swap_apply_right] at h
    rw [hS i hi,one_mul,h]
  rw [← nsmul_eq_mul,← sum_const,← sum_congr rfl he]
  refine (sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (hu i).le
    (show 0 ≤ J_func i (Fhat hu) from integral_nonneg fun _ => sq_nonneg _))).trans_eq ?_
  rw [← inner_A_u_self,hf.2.2,inner_smul_right,real_inner_self_eq_norm_sq,hf.1,one_pow,mul_one]

def loss (ε m D N : ℝ) := ε + D/m + (1/ε)^2*(1-N*D)

lemma snoc_le (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b) : M_var a ≤ M_var (Fin.snoc a b) := by
  rw [← M_var_snoc_zero ha]
  exact M_var_mono (Fin.lastCases (by simp) (fun i => by simpa using ha i))
    (Fin.lastCases (by simpa using hb) (fun i => by simp))

theorem stability_pos (ha : ∀ i,0 < a i) (hm : m = M_var a) (hm0 : 0 < m)
    (ht : T = M_var (Fin.snoc a 1)) (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S,a i = 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (T-m)*(qThresh m b - loss ε m (T-m) S.card) ≤ M_var (Fin.snoc a b) - m := by
  let u : Fin (n+2) → ℝ := Fin.snoc a 1
  let j := Fin.last (n+1)
  have hu : ∀ i, 0 < u i := Fin.lastCases (by simp [u]) (fun i => by simpa [u] using ha i)
  have ha' := fun i => (ha i).le
  have hmt : m < T := by
    rw [hm,ht,← M_var_snoc_zero ha']
    exact strict_coord_mono_all (Fin.lastCases (by simp) (fun i => by simpa using ha' i))
      (Fin.lastCases (by simp) (fun i => by simp)) ⟨j,by simp [j]⟩
  have h₁ : T * (T-m) ≤ J_func j (Fhat hu) := by
    rw [hm,ht]
    simpa only [one_pow,div_one] using weighted_deletion_ineq_pos ha zero_lt_one
  have h₂ : (S.card : ℝ) * J_func j (Fhat hu) ≤ T := by
    rw [ht]
    have h' := unit_budget hu j (by simp [j,u]) (S.map Fin.castSuccEmb) (by
      intro i hi
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
      simp [u,hS l hl])
    simpa only [card_map] using h'
  have ht0 := hm0.trans hmt
  have hd := sub_pos.mpr hmt
  have hj := (mul_pos ht0 hd).trans_le h₁
  have hn : (S.card : ℝ)*(T-m) ≤ 1 := by
    apply le_of_mul_le_mul_left _ ht0
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hr : m ≤ M_var (Fin.snoc a b) := hm.trans_le (snoc_le ha' hb)
  have hg : M_var (Fin.snoc a b) ≤ T := by
    rw [ht]
    exact M_var_mono (Fin.lastCases (by simpa using hb) (fun i => by simpa using ha' i))
      (Fin.lastCases (by simpa using hb1) (fun i => by simp))
  have hn' := sub_nonneg.mpr hn
  rcases hb.eq_or_lt with hb|hb
  · subst b
    have hx : 0 ≤ loss ε m (T-m) S.card := by unfold loss;positivity
    simp only [qThresh,lt_self_iff_false,↓reduceIte]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)) (sub_nonneg.mpr hr)
  let α := max ε ((M_var (Fin.snoc a b)-m)/(T-m))
  have hα : ε ≤ α := le_max_left _ _
  have hα0 := hε.trans_le hα
  have hα1 : α ≤ 1 := max_le hε1 ((div_le_one hd).mpr (by linarith))
  have hl : M_var (Fin.snoc a b) ≤ m+α*(T-m) := by
    linarith [(div_le_iff₀ hd).mp (show (M_var (Fin.snoc a b)-m)/(T-m) ≤ α from le_max_right _ _)]
  have he : A_u u (Fhat hu) = T • Fhat hu := by rw [ht]; exact (Fhat_spec hu).2.2
  have hq := tilt_cost (a:=a) ha' hm hm0 hmt he (Fhat_spec hu).1
    hj h₂ hn hb hb1 hα0 hα1 rfl hl
  have hcs : (1/α)^2 ≤ (1/ε)^2 :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hε hα) _
  have hx : α ≤ ε + ((M_var (Fin.snoc a b)-m)/(T-m)) :=
    max_le (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr) hd.le))
      (le_add_of_nonneg_left hε.le)
  rw [mul_comm,← le_div_iff₀ hd]
  unfold loss
  linarith [mul_le_mul_of_nonneg_right hcs hn']

end
end MaynardTaoAnalytic.Append

