module

public import MaynardTaoAnalytic.PrefixLoss

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The local estimate at an arbitrary prefix, expressed in terms of
the two neighboring unit losses and the unweighted norm. -/
open MaynardTaoAnalytic.Append (step total)
variable {ε : ℝ}

theorem marked_step (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    ∃ δ : ℝ,0 < δ ∧ δ ≤ 1 ∧ ∀ {k : ℕ} {v : Fin k → ℝ} {b m T U V N : ℝ}
      (S : Finset (Fin k)), (∀ i,0 < v i) → (∀ i ∈ S,v i = 1) → 0 < b →
      m = M_var_any v → T = M_var_any (Fin.snoc v 1) →
      U = M_var_any (Fin.snoc (Fin.snoc v 1) 1) → V = M_var_any (Fin.snoc (Fin.snoc v 1) b) →
      N = (S.card:ℝ)+1 → 1 ≤ m → 1/m ≤ δ → T*(1-N*(T-m)) ≤ δ →
      T*(1-N*(U-T)) ≤ δ → (1-3*ε)*qThresh T b ≤ N*(V-T) := by
  obtain ⟨δ,hδ,hδ',h⟩ := saturated_step hε hε'
  refine ⟨δ,hδ,hδ',?_⟩
  intro k v b m T U V N S hv hS hb hm ht hu hx hn hm1 hm' h₁ h₂
  cases k with
  | zero => rw [hm] at hm1;change (1:ℝ) ≤ 0 at hm1;norm_num at hm1
  | succ k =>
    have hq : U-T = inc (Fin.snoc v 1) 1 := by rw [hu,ht];rfl
    have hc : V-T = inc (Fin.snoc v 1) b := by rw [hx,ht];rfl
    rw [hq] at h₂
    rw [hc]
    exact h S hv hS hb hm ht hn hm1 hm' h₁ h₂

theorem prefix_accuracy (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    ∃ δ : ℝ,0 < δ ∧ δ ≤ 1 ∧ ∀ {n h : ℕ} (b : Fin h → ℝ) {t z : ℝ},
      (∀ i,0 < b i) → 0 < t → 1 ≤ Mk_val n → 1/Mk_val n ≤ δ →
      z ≤ n+1 → total (n+1) b*pairLoss z n b ≤ δ →
      (1-3*ε)*qThresh (total (n+1) b) t ≤ ((n:ℝ)+1)*addGain (n+1) b t := by
  obtain ⟨δ,hδ,hδ',h⟩ := marked_step hε hε'
  refine ⟨δ,hδ,hδ',?_⟩
  intro n l b t z hb ht hm1 hm' hz hp
  obtain ⟨S,hc,hS⟩ := list_marks n b
  have hmn : Mk_val n ≤ total n b := prefix_Mk_le (fun i => (hb i).le)
  have hmt : 1 ≤ total n b := hm1.trans hmn
  have hv := list_pos n hb
  have hlo : total (n+1) b = M_var_any (Fin.snoc (Append.list n b) 1) :=
    (snoc_unit_prefix n (fun i => (hb i).le)).symm
  have hN : (n:ℝ)+1 = S.card+1 := by rw [hc]
  have hu := fun j => (Append.step_bound j (fun i => (hb i).le)).1
  have hT : 0 ≤ total (n+1) b := M_var_any_nonneg _
  have h₁ : 1-((n:ℝ)+1)*(total (n+1) b-total n b) ≤ pairLoss z n b := by
    refine le_trans ?_ (le_add_of_nonneg_right (loss_nonneg hb
      (by push_cast;linarith : z ≤ (↑(n+1:ℕ):ℝ)+1)) : loss z n b ≤ pairLoss z n b)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hz (hu n)) _
  have h₂ : 1-((n:ℝ)+1)*(total (n+2) b-total (n+1) b) ≤ pairLoss z n b := by
    refine le_trans ?_ (le_add_of_nonneg_left (loss_nonneg hb hz) :
      loss z (n+1) b ≤ pairLoss z n b)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hz (hu (n+1))) _
  exact h S hv hS ht rfl hlo (prefix_pair n hb).symm (prefix_two n hb ht).symm hN hmt
    ((one_div_le_one_div_of_le (by linarith) hmn).trans hm')
    ((mul_le_mul_of_nonneg_left h₁ hT).trans hp) ((mul_le_mul_of_nonneg_left h₂ hT).trans hp)

end
end MaynardTaoAnalytic.Relative

