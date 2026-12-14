module

public import MaynardTaoAnalytic.SectorBarrier

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exponential loss across a threshold-count layer. -/
open Set Topology
variable {n : ℕ} {ε k c r a : ℝ} {f : L2Simplex (n+2)}

private lemma cross_budget {N T X Y Z : ℝ} (hN : 0 < N) (ht : 0 < T)
    (hk : 0 < k) (hc : 0 < c) (hz : c*X ≤ Z)
    (h : (∀ t : ℝ,2*t*Z ≤ t^2*(N*(k/(N*T)))*X + T*Y) ∨
         (∀ t : ℝ,2*t*Z ≤ t^2*(N*(k/(N*T)))*Y + T*X)) :
    c^2/k*X ≤ Y := by
  have he : N*(k/(N*T)) = k/T := by field_simp
  rcases h with h|h
  · have h' := h (T*c/k)
    rw [he] at h'
    field_simp at h' ⊢
    linarith [mul_le_mul_of_nonneg_left hz hc.le]
  · have h' := h (T/c)
    rw [he] at h'
    field_simp at h' ⊢
    linarith [mul_le_mul_of_nonneg_left hz hc.le]

lemma one_layer (hk : 0 < k) (hc : 0 < c) (plus : Bool)
    {F : Vec (n+2) → ℝ} (hF : Trial F)
    (hz : let S := tailSet n plus (k/(1+k)) a
          let U := tailSet n plus (k/(1+k)) (a-1/((n+2:ℕ):ℝ))
          c*mass (S.indicator F) ≤ form (S.indicator F) ((U \ S).indicator F)) :
    let S := tailSet n plus (k/(1+k)) a
    let U := tailSet n plus (k/(1+k)) (a-1/((n+2:ℕ):ℝ))
    c^2/k * mass (S.indicator F) ≤ mass ((U \ S).indicator F) := by
  intro S U
  let G := S.indicator F
  let H := (U \ S).indicator F
  let N := ((n+2:ℕ):ℝ)
  let T := Mk_val (n+2)
  have hT : 0 < T := (M_var_nonneg _).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  have hN : 0 < N := by unfold N;positivity
  have hS : MeasurableSet S := tail_meas _ _ _ _
  have hU : MeasurableSet U := tail_meas _ _ _ _
  have hg : Trial G := hF.cut hS
  have hh : Trial H := hF.cut (hU.diff hS)
  have hv (x) (hx : G x ≠ 0) : a ≤ score plus (k/(1+k)) x := indicator_support hx
  have hw (x) (hx : H x ≠ 0) : score plus (k/(1+k)) x < a :=
    lt_of_not_ge (indicator_support hx).2
  refine cross_budget hN hT hk hc hz ?_
  cases plus
  · right
    change ∀ t : ℝ,2*t*form G H ≤ t^2*(N*(k/(N*T)))*mass H + T*mass G
    rw [hg.form_symm hh]
    intro t
    refine short_cross hh hg (by positivity) ?_ t
    intro i x y hx hy
    refine cross_short (t:=y) hk (hh.supp x hx) ?_
    have h := (hw x hx).trans_le (hv _ hy)
    simp only [score,Bool.false_eq_true,↓reduceIte] at h
    linarith
  · left
    intro t
    refine short_cross hg hh (by positivity) ?_ t
    intro i x y hx hy
    refine cross_short (t:=y) hk (hg.supp x hx) ?_
    have h := (hw _ hy).trans_le (hv x hx)
    simp only [score,↓reduceIte] at h
    linarith

def tailMass (f : L2Simplex (n+2)) (plus : Bool) (q a : ℝ) :=
  mass ((tailSet n plus q a).indicator (onSimplex (n+2) f))

lemma layer_decay (hk : 0 < k) (he : 0 < ε) (hb : barrier n k ε)
    (heig : A_u (fun _ => 1) f = r • f) (hr : Mk_val (n+2)-ε^2/32 ≤ r)
    (plus : Bool) (ha : ε/2 ≤ a) :
    (1+(ε^2/32)^2/k)*tailMass f plus (k/(1+k)) a ≤
      tailMass f plus (k/(1+k)) (a-1/((n+2:ℕ):ℝ)) := by
  let q := k/(1+k)
  let S := tailSet n plus q a
  let U := tailSet n plus q (a-1/((n+2:ℕ):ℝ))
  let F := onSimplex (n+2) f
  let G := S.indicator F
  let H := (U \ S).indicator F
  have hS : MeasurableSet S := tail_meas _ _ _ _
  have hU : MeasurableSet U := tail_meas _ _ _ _
  have hs : S ⊆ U := fun _ hx => le_trans
    (sub_le_self a (show (0:ℝ) ≤ 1/((n+2:ℕ):ℝ) by positivity)) hx
  have hF : Trial F := trial_ext f
  have h₁ : form G F = r*mass G := eigen_projection heig hS
  have h₂ : form G F = form G G + form G H := form_layer hF plus q a
  have h₃ : form G G ≤ (Mk_val (n+2)-2*(ε^2/32))*mass G :=
    hb plus a ha G (hF.cut hS) (fun _ hx => indicator_support hx)
  have hz : ε^2/32*mass G ≤ form G H := by
    linarith [mul_le_mul_of_nonneg_right hr (mass_pos G)]
  have h₄ : (ε^2/32)^2/k * mass G ≤ mass H :=
    one_layer (a:=a) hk (by positivity) plus hF hz
  change (1+(ε^2/32)^2/k)*mass G ≤ mass (U.indicator F)
  rw [mass_layer hF hS hU hs,add_mul,one_mul]
  exact add_le_add_right h₄ _

lemma tailMass_le_one (hf : ‖f‖ = 1) (plus : Bool) (q a : ℝ) : tailMass f plus q a ≤ 1 := by
  have hF := trial_ext f
  have hn : mass (onSimplex (n+2) f) = 1 := by
    change I_func _ f = 1;rw [L2Simplex.I_func_eq_norm_sq,hf,one_pow]
  refine le_trans ?_ hn.le
  refine integral_mono (hF.cut (tail_meas n plus q a)).sq hF.sq fun x => ?_
  by_cases hx : x ∈ tailSet n plus q a <;> simp [hx,sq_nonneg]

lemma one_side (hk : 0 < k) (he : 0 < ε) (hb : barrier n k ε) (hf : ‖f‖ = 1)
    (heig : A_u (fun _ => 1) f = r • f) (hr : Mk_val (n+2)-ε^2/32 ≤ r) (plus : Bool) :
    tailMass f plus (k/(1+k)) ε ≤
      ((1+(ε^2/32)^2/k)^⌊ε*((n+2:ℕ):ℝ)/2⌋₊)⁻¹ := by
  let N := ((n+2:ℕ):ℝ)
  let q := k/(1+k)
  let B := 1+(ε^2/32)^2/k
  have hB : 0 < B := by unfold B;positivity
  have hN : 0 < N := by unfold N;positivity
  have hiter (l : ℕ) (hl : (l:ℝ) ≤ ε*N/2) :
      B^l * tailMass f plus q ε ≤ tailMass f plus q (ε-l/N) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ] at hl
      have ha : ε/2 ≤ ε-l/N := by
        rw [le_sub_comm,div_le_iff₀ hN];linarith
      rw [pow_succ',mul_assoc,Nat.cast_succ,add_div,← sub_sub]
      exact (mul_le_mul_of_nonneg_left (ih (by linarith)) hB.le).trans
        (layer_decay hk he hb heig hr plus ha)
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (hiter _ (Nat.floor_le (by positivity))).trans (tailMass_le_one hf _ _ _)

theorem empirical_exponential_tail {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (he : 0 < ε) (he1 : ε < 1) :
    let K := q/(1-q)
    let c := ε^2/32
    ∀ᶠ n : ℕ in atTop, ∀ f : L2Simplex (n+2), ‖f‖ = 1 →
      ∀ r : ℝ, A_u (fun _ => 1) f = r • f → Mk_val (n+2)-c ≤ r →
      (∫ x in {v : Vec (n+2) | ε ≤ |empirical q v-q|}, (onSimplex (n+2) f x)^2) ≤
        2*((1+c^2/K)^⌊ε*((n+2:ℕ):ℝ)/2⌋₊)⁻¹ := by
  intro K c
  have hk : 0 < K := div_pos hq.1 (sub_pos.mpr hq.2)
  have heq : K/(1+K) = q := by
    have h := sub_pos.mpr hq.2
    rw [div_eq_iff (by positivity)]
    unfold K;field_simp;ring
  filter_upwards [barrier_eventually hk he he1] with n hn
  intro f hf r h hr
  have h₁ := one_side hk he hn hf h hr true
  have h₂ := one_side hk he hn hf h hr false
  rw [heq] at h₁ h₂
  let B := {v : Vec (n+2) | ε ≤ |empirical q v-q|}
  have hm : MeasurableSet B := measurableSet_le measurable_const (continuous_abs.measurable.comp ((empirical_meas n q).sub_const q))
  let H := onSimplex (n+2) f
  have ht : Trial H := trial_ext f
  change (∫ x in B,H x^2) ≤ _
  suffices hB : (∫ x in B,H x^2) ≤ tailMass f true q ε + tailMass f false q ε by
    unfold c;linarith
  unfold tailMass mass
  rw [← integral_indicator hm,← integral_add (ht.cut (tail_meas n true q ε)).sq
    (ht.cut (tail_meas n false q ε)).sq]
  refine integral_mono (ht.sq.indicator hm)
    ((ht.cut (tail_meas n true q ε)).sq.add (ht.cut (tail_meas n false q ε)).sq) fun x => ?_
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    change ε ≤ |empirical q x-q| at hx
    rcases le_abs.mp hx with hpos|hneg
    · have hp : x ∈ tailSet n true q ε := hpos
      rw [indicator_of_mem hp]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hp : x ∈ tailSet n false q ε := by
        change ε ≤ q - empirical q x;linarith
      rw [indicator_of_mem hp]
      exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [indicator_of_notMem hx]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

end
end MaynardTaoAnalytic.Empirical
