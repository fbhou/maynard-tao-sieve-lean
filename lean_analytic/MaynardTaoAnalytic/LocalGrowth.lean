module

public import MaynardTaoAnalytic.CountPath

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A local growth estimate. Only about N/(log N)^2 of the
coordinates are assigned to the short interval. -/

private lemma comparison_arithmetic {q e T B R t K z x : ℝ}
    (hq : 0 < q) (he : q ≤ e) (he1 : e ≤ 1/16) (ht : 1 ≤ T)
    (hB : 0 ≤ B) (hB' : B ≤ q*e) (hr : R = 1-q/T) (hkt : K*t = q^2/T)
    (hz : 1-e ≤ z)
    (hc : R*(T-B) + 2*((1-2*e)*√(K*t*R*(T-B)))*z ≤ x) :
    T+q*(1-10*e) ≤ x := by
  have hT : 0 < T := by linarith
  have hR : 1-e ≤ R := by
    rw [hr]; exact sub_le_sub_left ((div_le_self hq.le ht).trans he) _
  have h₁ : T*(1-e) ≤ T-B := by
    linarith [mul_le_mul_of_nonneg_right (show q ≤ T by linarith) (hq.le.trans he)]
  have hroot : q*(1-e) ≤ √(K*t*R*(T-B)) := by
    apply Real.le_sqrt_of_sq_le
    rw [hkt,mul_assoc]
    have hnn : 0 ≤ 1-e := by linarith
    have h₂ := mul_le_mul hR h₁ (mul_nonneg hT.le hnn) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sq_nonneg _) hT.le))
    exact le_of_eq (by field_simp)
  have hx : R*(T-B) ≥ T-q-q*e := by
    have hR' : R ≤ 1 := by rw [hr];exact sub_le_self _ (by positivity)
    have hRT : R*T=T-q := by rw [hr,sub_mul,one_mul,div_mul_cancel₀ _ hT.ne']
    linarith [mul_le_of_le_one_left hB hR']
  have hl : 2*((1-2*e)*(q*(1-e)))*(1-e) ≤ 2*((1-2*e)*√(K*t*R*(T-B)))*z := by
    have hnn : 0 ≤ 1-e := by linarith
    have hnn' : 0 ≤ 1-2*e := by linarith
    gcongr
  linarith [mul_nonneg (sq_nonneg e) (mul_nonneg hq.le (show 0 ≤ 10-4*e by linarith)),
    mul_pos hq (hq.trans_le he)]

theorem local_comparison {n r W : ℕ} {L : ℝ} (hL : Zone L)
    (hn : (↑(n+1:ℕ):ℝ) ≤ exp L)
    (hw : 2 ≤ W) (hwr : W ≤ r) (hr : r < n)
    (ht : L-2 ≤ Mk_val (r+1)) (hd : chainLoss W L ≤ 1/(16*L^3))
    (he : 5/((W:ℝ)^2+1) ≤ angleError L)
    (hq : ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ) ≤ angleError L)
    (hb : chainLoss W L ≤ ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ)*angleError L) :
    Mk_val (r+1) + ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ)*(1-10*angleError L) ≤ Mk_val (n+1) := by
  let T := Mk_val (r+1)
  let N := ((n+1:ℕ):ℝ)
  let K := ((n-r:ℕ):ℝ)
  let q := K/N
  let t := q/(N*T)
  let R := 1-q/T
  have hl := hL.1
  have hT : 1 ≤ T := by unfold T;linarith
  have hT0 : 0 < T := by linarith
  have hN : 0 < N := by unfold N; positivity
  have hK : 0 < K := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
  have hq0 : 0 < q := by unfold q;positivity
  have he1 := hL.2.2.2.2
  change q ≤ angleError L at hq
  have hr0 : 0 < R := sub_pos.mpr ((div_lt_one hT0).mpr (by linarith))
  have hplan : Plan n r W L t R := by
    refine ⟨hL,hn,hwr,hr.le,by unfold t;positivity,hr0,?_,ht,hd⟩
    change R + N*t ≤ 1
    unfold R t
    exact le_of_eq (by field_simp;ring)
  have hkt : K*t = q^2/T := by unfold t q;field_simp
  have hb0 : 0 ≤ chainLoss W L := mul_nonneg (by positivity) (width_pos hL.pos).le
  exact comparison_arithmetic hq0 hq he1 hT hb0 hb rfl hkt (sub_le_sub_left he 1)
    (hplan.lower hw)

end
end MaynardTaoAnalytic.Rates
