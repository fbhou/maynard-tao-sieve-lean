module

public import MaynardTaoAnalytic.LightRatio

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A uniform single step under simultaneous control of the adjacent
unit increments. This includes marked weights above one. -/
open Finset
variable {n : ℕ} {a : Fin (n+1) → ℝ} {N T D d b ε η x : ℝ}

lemma stable_loss (hT : 1 ≤ T) (hd1 : d ≤ 1)
    (hx : 0 < x) (ht : 1/T ≤ x) (hne : T*(1-N*d) ≤ x^3) :
    Append.loss x T d N ≤ 3*x := by
  have h₁ := (div_le_div_of_nonneg_right hd1 (by linarith : 0 ≤ T)).trans ht
  have h₂ : 1-N*d ≤ x^3 := by
    by_cases h : 0 ≤ 1-N*d
    · linarith [mul_le_mul_of_nonneg_right hT h]
    linarith [pow_pos hx 3]
  have h₃ : (1/x)^2*(1-N*d) ≤ x :=
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by field_simp)
  unfold Append.loss;linarith

lemma stable_step (ha : ∀ i,0 < a i) (S : Finset (Fin (n+1))) (hS : ∀ i ∈ S,a i = 1)
    (hb : 0 < b) (ht : T = M_var a) (hT : 1 ≤ T) (hd : d = inc a 1)
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hx : 0 < x) (hx1 : x ≤ 1)
    (ht' : 1/T ≤ x) (hne : T*(1-(S.card:ℝ)*d) ≤ min ε (x^3))
    (hq : 3*x ≤ ε*qThresh T b) :
    (1-3*ε)*qThresh T b ≤ (S.card:ℝ)*inc a b := by
  have hd0 : 0 < d := hd.symm ▸ inc_pos ha zero_lt_one
  have hd1 : d ≤ 1 := by
    have h := unit_cap ha S hS
    rw [← hd] at h
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hd0.le]
  have hnd := (unit_accuracy hT hε hε' (hne.trans (min_le_left _ _))).1
  have hq' := qThresh_nonneg T b
  have hy : d*((1-ε)*qThresh T b) ≤ inc a b := by
    rcases le_total b 1 with hb1|hb1
    · have hz := Append.stability_pos ha ht (by linarith) rfl S hS hb.le hb1 hx hx1
      rw [ht] at hz
      have he : M_var (Fin.snoc a 1)-M_var a = d := hd.symm
      rw [he,← ht] at hz
      have hl := stable_loss hT hd1 hx ht' (hne.trans (min_le_right _ _))
      have h' : (1-ε)*qThresh T b ≤ qThresh T b - Append.loss x T d S.card := by linarith
      exact (mul_le_mul_of_nonneg_left h' hd0.le).trans (by rw [ht] at hz ⊢;exact hz)
    rw [hd,ht]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (qThresh_nonneg _ _) (by linarith))
      (inc_pos ha zero_lt_one).le).trans (unit_heavy ha hb1)
  have h₁ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) S.card)
  have h₂ := mul_le_mul_of_nonneg_right hnd (mul_nonneg (by linarith : 0 ≤ 1-ε) hq')
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg ε) hq',mul_nonneg hε.le hq']

theorem saturated_step (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    ∃ δ : ℝ,0 < δ ∧ δ ≤ 1 ∧ ∀ {k : ℕ} {v : Fin (k+1) → ℝ} {b m T N : ℝ}
      (S : Finset (Fin (k+1))), (∀ i,0 < v i) → (∀ i ∈ S,v i = 1) →
      0 < b → m = M_var v → T = M_var (Fin.snoc v 1) → N = (S.card:ℝ)+1 →
      1 ≤ m → 1/m ≤ δ → T*(1-N*(T-m)) ≤ δ → T*(1-N*inc (Fin.snoc v 1) 1) ≤ δ →
      (1-3*ε)*qThresh T b ≤ N*inc (Fin.snoc v 1) b := by
  obtain ⟨η,hη,hη',hh⟩ := tiny_increment_lower hε hε'
  let x := ε*η/3
  have hx : 0 < x := by unfold x;positivity
  have hx1 : x ≤ 1 := by unfold x;nlinarith
  let δ := min (min x η) (min ε (x^3))
  have hδ : 0 < δ := by unfold δ;positivity
  have h₁ : δ ≤ x := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,h₁.trans hx1,?_⟩
  intro k v b m T N S hv hS hb hm ht hn hm1 hm' hne hn'
  have he : T-m = inc v 1 := by rw [ht,hm];rfl
  have hm0 : 0 < m := by linarith
  have hd : 0 < T-m := by rw [he];exact inc_pos hv zero_lt_one
  have ht1 : 1 ≤ T := by linarith
  rcases le_total (qThresh T b) η with hq|hq
  · rw [hn] at hne ⊢
    have hnd : ((S.card:ℝ)+1)*(T-m) ≤ 1 := he.symm ▸ unit_cap hv S hS
    have hd1 : T-m ≤ 1 := by
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hd.le]
    exact hh S hv hS hb hm ht he rfl hm1
      ((div_le_div_of_nonneg_right hd1 hm0.le).trans (hm'.trans h₂)) (hne.trans h₂) hq
  let U := insert (Fin.last (k+1)) (S.map Fin.castSuccEmb)
  have hu : ∀ i ∈ U,Fin.snoc (α:=fun _ => ℝ) v 1 i = 1 := by
    intro i hi
    rcases mem_insert.mp hi with he'|he'
    · simp [he']
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp he'
    simp [hS l hl]
  have hc : (U.card:ℝ) = N := by
    unfold U
    rw [card_insert_of_notMem,card_map,Nat.cast_add,Nat.cast_one,hn]
    simp only [Finset.mem_map,Fin.castSuccEmb_apply,not_exists,not_and]
    exact fun i _ => Fin.castSucc_ne_last i
  rw [← hc] at hn' ⊢
  exact stable_step (positive_snoc hv zero_lt_one) U hu hb ht ht1 rfl hε hε' hx hx1
    ((one_div_le_one_div_of_le hm0 (by linarith : m ≤ T)).trans (hm'.trans h₁))
    (hn'.trans (min_le_right _ _)) (by unfold x;nlinarith)

end
end MaynardTaoAnalytic.Relative

