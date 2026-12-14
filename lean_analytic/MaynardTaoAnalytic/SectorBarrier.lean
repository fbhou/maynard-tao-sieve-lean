module

public import MaynardTaoAnalytic.SectorLayer

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Variational barrier on each side of a quantile. -/
open Set Topology
variable {n : ℕ} {k ε : ℝ}

def barrier (n : ℕ) (k ε : ℝ) : Prop :=
  ∀ (plus : Bool) (a : ℝ), ε/2 ≤ a → ∀ G : Vec (n+2) → ℝ, Trial G →
    (∀ x,G x ≠ 0 → x ∈ tailSet n plus (k/(1+k)) a) →
    form G G ≤ (Mk_val (n+2)-2*(ε^2/32))*mass G

theorem barrier_eventually (hk : 0 < k) (he : 0 < ε) (he1 : ε < 1) :
    ∀ᶠ n in atTop, barrier n k ε := by
  have hη : 0 < ε^2/480 := by positivity
  have hη1 : ε^2/480 ≤ 1 := by nlinarith
  filter_upwards [bill_penalty hk hη hη1] with n hn
  intro plus a ha G hG hs
  let N := ((n+2:ℕ):ℝ)
  let T := Mk_val (n+2)
  have hT : 0 < T := (M_var_nonneg _).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  have hN : 0 < N := by unfold N;positivity
  have h := cell_energy hG hN hT hk hn.1
  have hshort : 0 ≤ 1/N*(∑ i,residue i N T (k/(N*T)) G) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hcost : (∫ x,bill N T k x * G x^2) ≤ -(2*(ε^2/32))*mass G := by
    rw [mass,← integral_const_mul]
    refine integral_mono (bill_int hG hN hT hk) (hG.sq.const_mul _) fun x => ?_
    by_cases hz : G x = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hx := hG.supp x hz
    have hlow : (ε/2)^2 ≤ (empirical (k/(1+k)) x - k/(1+k))^2 := by
      have hq : ε/2 ≤ score plus (k/(1+k)) x := ha.trans (hs x hz)
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ε/2) hq 2
      cases plus
      · change _ ≤ (k/(1+k) - empirical (k/(1+k)) x)^2 at hsq
        linarith
      · exact hsq
    rw [count_identity hk hx] at hlow
    have hv : bill N T k x + 1/3*((1-ratio N k (high (k/scale n) x).card)/(1+k))^2 ≤
        5*(ε^2/480) := hn.2 x hx
    change (ε/2)^2 ≤ ((1-ratio N k (high (k/scale n) x).card)/(1+k))^2 at hlow
    linarith [sq_nonneg ε]
  change (∑ i,energy i G) ≤ (T-2*(ε^2/32))*mass G
  unfold mass at *
  linarith

lemma eigen_projection {f : L2Simplex (n+2)} {r : ℝ}
    (he : A_u (fun _ => 1) f = r • f) {S : Set (Vec (n+2))} (hS : MeasurableSet S) :
    let F := onSimplex (n+2) f
    form (S.indicator F) F = r * mass (S.indicator F) := by
  intro F
  have hf : Trial F := trial_ext f
  have hl : hf.lift = f := by
    apply Lp.ext
    filter_upwards [hf.ae,ae_restrict_mem (simplex_measurableSet _)] with x h hx
    rw [h]; exact indicator_of_mem hx _
  let hg := hf.cut hS
  have hi : ⟪hg.lift,f⟫ = ⟪hg.lift,hg.lift⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.ae,ae_restrict_mem (simplex_measurableSet _)] with x hx hy
    have hfx : F x = f x := indicator_of_mem hy _
    by_cases h : x ∈ S
    · rw [hx,indicator_of_mem h,hfx]
    · rw [hx,indicator_of_notMem h];simp
  rw [hg.form_eq hf,hl,he,inner_smul_right,hi,real_inner_self_eq_norm_sq,hg.norm,mass]

end
end MaynardTaoAnalytic.Empirical
