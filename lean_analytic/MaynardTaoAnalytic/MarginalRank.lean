module

public import MaynardTaoAnalytic.MarginalForm

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The variational rank argument. Above the previous norm every
eigenvector is symmetric. One scalar constraint on its marginal is
enough to bound the second eigenvalue. -/
open Gap Relative
variable {n : ℕ} {T : ℝ}

def Cap (n : ℕ) (T : ℝ) := ∀ h : Vec n → ℝ, Symmetric h → marginalQ h ≤ T*mass h
def Rank (n : ℕ) (T : ℝ) := ∀ h g : Vec n → ℝ, Symmetric h → Symmetric g →
  ∃ c d : ℝ,(c ≠ 0 ∨ d ≠ 0) ∧
    marginalQ (fun x => c*h x+d*g x) ≤ T*mass (fun x => c*h x+d*g x)

lemma rank_from_dot {w : Vec n → ℝ} (hw : BFn w)
    (h : ∀ F : Vec n → ℝ,Symmetric F → Relative.dot F w = 0 → marginalQ F ≤ T*mass F) :
    Rank n T := by
  intro F G hF hG
  by_cases he : Relative.dot F w = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simpa using h F hF he⟩
  let c := -Relative.dot G w
  let d := Relative.dot F w
  refine ⟨c,d,Or.inr he,h _ (hF.mix hG c d) ?_⟩
  have hi := (hF.toFit.scale c).prod hw
  have hj := (hG.toFit.scale d).prod hw
  unfold Relative.dot
  simp_rw [add_mul]
  rw [integral_add hi hj]
  change Relative.dot (fun x => c*F x) w + Relative.dot (fun x => d*G x) w = 0
  rw [dot_scale,dot_scale];unfold c d;ring

lemma symmetric_implication {F : Vec (n+1) → ℝ} (hF : Symmetric F)
    (h : marginalQ (marginal F) ≤ T*mass (marginal F)) :
    let f := hF.toFit.trial.lift
    ‖A_u (units (n+1)) f‖^2 ≤ (1+T)*⟪A_u (units (n+1)) f,f⟫ := by
  intro f
  obtain ⟨h₁,h₂⟩ := symmetric_form hF
  rw [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (n+1))]

lemma Cap.top (hc : Cap (n+1) T) : Mk_val (n+2) ≤ 1+T := by
  let hu := units_pos (n+2)
  have h := Fhat_spec hu
  have htop : Mk_val (n+1) < Mk_val (n+2) := Mk_val_strict_mono (Nat.lt_succ_self _)
  obtain ⟨F,hF,he⟩ := raw_eigen htop h.2.2
  have hh := symmetric_implication hF (hc _ hF.marg)
  dsimp only at hh
  rw [he,h.2.2,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_self_eq_norm_sq,h.1,one_pow,mul_one,mul_one] at hh
  change Mk_val (n+2)^2 ≤ (1+T)*Mk_val (n+2) at hh
  rw [sq] at hh
  exact le_of_mul_le_mul_right hh ((Mk_val_nonneg _).trans_lt htop)

lemma span_test {p : ℕ} {u : Fin (p+1) → ℝ} {f g : L2Simplex (p+1)}
    {s t R c d : ℝ} (hR : 0 < R) (hs : R < s) (ht : R < t)
    (hf : f ≠ 0) (hg : g ≠ 0) (ho : ⟪g,f⟫ = 0)
    (he : A_u u f = s • f) (he' : A_u u g = t • g)
    (h : c ≠ 0 ∨ d ≠ 0) :
    let v := c • f+d • g
    R*⟪A_u u v,v⟫ < ‖A_u u v‖^2 := by
  intro v
  have hf' := norm_pos_iff.mpr hf
  have hg' := norm_pos_iff.mpr hg
  have h₁ : 0 < s := hR.trans hs
  have h₂ : 0 < t := hR.trans ht
  have hz : 0 < c^2*‖f‖^2*s*(s-R)+d^2*‖g‖^2*t*(t-R) := by
    have h₃ := sub_pos.mpr hs
    have h₄ := sub_pos.mpr ht
    rcases h with h|h <;> positivity
  have hfg : ⟪f,g⟫ = 0 := (real_inner_comm _ _).trans ho
  unfold v
  simp only [map_add,map_smul,he,he',← real_inner_self_eq_norm_sq,inner_add_left,
    inner_add_right,inner_smul_right,real_inner_smul_left,ho,hfg,mul_zero,add_zero,zero_add]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith only [hz]

theorem Rank.second_le (hr : Rank (n+1) T) (hm : Mk_val (n+1) ≤ 1+T) :
    second n ≤ 1+T := by
  by_contra! h
  have ht : 1+T < Mk_val (n+2) := h.trans (lambda2_lt_M_var (units_pos _))
  have h₀ : 0 < 1+T := lt_of_lt_of_le (by
    have hl := Mk_val_mono (show 1 ≤ n+1 by omega)
    rw [Mk_val_one] at hl;linarith) hm
  let hu := units_pos (n+2)
  have hf := Fhat_spec hu
  obtain ⟨g,hg,ho,hg',_⟩ := second_symmetric (hm.trans_lt h)
  obtain ⟨F,hF,hF'⟩ := raw_eigen (hm.trans_lt ht) hf.2.2
  obtain ⟨G,hG,hG'⟩ := raw_eigen (hm.trans_lt h) hg'
  obtain ⟨c,d,hcd,hq⟩ := hr _ _ hF.marg hG.marg
  rw [← mix_marg hF hG] at hq
  have hh := symmetric_implication (hF.mix hG c d) hq
  dsimp only at hh
  rw [mix_lift hF hG,hF',hG'] at hh
  exact (span_test h₀ ht h (norm_ne_zero_iff.mp (by rw [hf.1];norm_num)) hg ho hf.2.2 hg' hcd).not_ge hh

end
end MaynardTaoAnalytic.Low

