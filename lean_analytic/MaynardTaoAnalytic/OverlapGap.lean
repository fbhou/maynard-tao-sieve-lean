module

public import MaynardTaoAnalytic.PowerControl
public import MaynardTaoAnalytic.SymmetricAverage

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A quantitative relation between any hypothetical very small gap
and the overlap of the two monotone approximations. -/
variable {n : ℕ} {N T α lam e : ℝ}

lemma Branch.approx {f : L2Simplex (n+2)} (hf : Branch lam f)
    (ht : T = Mk_val (n+2)) (ht1 : 1 ≤ T)
    (hl : lam ≤ T) (hN : N = (↑(n+2:ℕ):ℝ)) (k : ℕ) :
    ∃ F : Vec (n+2) → ℝ,∃ hF : Down F,
      ‖f-hF.toTrial.lift‖ ≤ k*(2*√(T-lam)) + N*(Mk_val (n+1)/T)^k := by
  obtain ⟨F,hF,h⟩ := sym_approx hf.sym _
    (complete_order hf.pos k T (by linarith))
  exact ⟨F,hF,h.trans (complete_bound hf ht ht1 hl hN k)⟩

lemma inner_le {n : ℕ} (f g : L2Simplex n) : ⟪f,g⟫ ≤ ‖f‖*‖g‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs];exact norm_inner_le_norm _ _)

lemma near_orth {n : ℕ} {f g F G : L2Simplex n}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (ho : ⟪f,g⟫ = 0)
    (hF : ‖f-F‖ ≤ e) (hG : ‖g-G‖ ≤ e) (he : e ≤ 1/4) : ⟪F,G⟫ ≤ 3*e := by
  have h₁ := inner_le (F-f) G
  have h₂ := inner_le f (G-g)
  have h₃ : ‖G‖ ≤ 2 := by
    have hv := norm_add_le (G-g) g
    rw [sub_add_cancel,norm_sub_rev G g] at hv
    linarith
  have he' := (norm_nonneg _).trans hF
  rw [inner_sub_left,norm_sub_rev F f] at h₁
  rw [inner_sub_right,ho,hf,norm_sub_rev G g] at h₂
  linarith only [h₁,h₂,hG,mul_le_mul hF h₃ (norm_nonneg _) he']

lemma gap_pos (n : ℕ) : 0 < gap n := (spectralGap_pos (units_pos (n+2))).1

theorem Narrow.gap_comparison (hn : Narrow n N T α) (ht1 : 1 ≤ T)
    (hs : Mk_val (n+1) < second n) (hd : gap n ≤ 1/N^4)
    (k : ℕ) (he : k*(2*√(gap n)) + N*(Mk_val (n+1)/T)^k ≤ e) (he' : e ≤ 1/4) :
    exp (-563*price N (10*α)) ≤ 24*e := by
  obtain ⟨f,g,hf,hg,ho⟩ := two_branches hs
  have hh : gap n = T-second n := by rw [gap_eq,hn.top]
  have hl : second n ≤ T := by linarith [gap_pos n]
  rw [hh] at hd he
  obtain ⟨F,hF,hx⟩ := hf.approx hn.top ht1 hl hn.dim k
  obtain ⟨G,hG,hy⟩ := hg.approx hn.top ht1 hl hn.dim k
  have h₁ := hn.overlap_lower hf hg hl hd hF hG (hx.trans (he.trans he')) (hy.trans (he.trans he'))
  have h₂ := near_orth hf.unit hg.unit ho (hx.trans he) (hy.trans he) he'
  linarith

end
end MaynardTaoAnalytic.Gap

