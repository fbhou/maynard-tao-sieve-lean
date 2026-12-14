module

public import MaynardTaoAnalytic.FockBalance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Weighted creation with the exact zeroth and first moments. -/
open Set
variable {n : ℕ} (w : Window) {δ T α A : ℝ} {f : State (n+1)}

def Window.mass (δ : ℝ) := ∫ y in Icc (0:ℝ) δ, (w.val y)^2
def Window.first (δ : ℝ) := ∫ y in Icc (0:ℝ) δ, y*(w.val y)^2

lemma C_pos (hf : ∀ p, 0 ≤ f p) (i : Fin (n+2)) (δ : ℝ) (p : Space (n+2)) :
    0 ≤ C w i δ f p := by
  unfold C
  by_cases h : p.2 i ∈ Icc (0:ℝ) δ
  · rw [indicator_of_mem h];exact mul_nonneg (w.pos _) (hf _)
  · rw [indicator_of_notMem h]

lemma weighted_diag (i : Fin (n+2)) (f : State (n+1)) (δ : ℝ) :
    D w i δ (C w i δ f) = fun p => w.mass δ*f p := by
  ext p
  rw [D,Window.mass,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  simp only [C,put_self,dropAt_put,indicator_of_mem ht]
  ring

lemma weighted_norm (hf : Good 3 f) (hn : pair f f = α) (hd : δ ≤ 1)
    (i : Fin (n+2)) : pair (C w i δ f) (C w i δ f) = α*w.mass δ := by
  rw [create_adjoint w i hf (C_good w hf i hd) hd,weighted_diag]
  unfold pair at *
  simp_rw [mul_left_comm (f _) (w.mass δ),integral_const_mul,hn]
  ring

lemma weighted_first (hf : Good 3 f) (hn : pair f f = α) (hd : δ ≤ 1)
    (i : Fin (n+2)) : pair (C w i δ f) (X i (C w i δ f)) = α*w.first δ := by
  have he : D w i δ (X i (C w i δ f)) = fun p => w.first δ*f p := by
    ext p
    rw [D,Window.first,← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [X,C,put_self,dropAt_put,indicator_of_mem ht]
    ring
  rw [create_adjoint w i hf ((C_good w hf i hd).X i) hd,he]
  unfold pair at *
  simp_rw [mul_left_comm (f _) (w.first δ),integral_const_mul,hn]
  ring

lemma weighted_cross (hf : Good 3 f) (hn : pair f f = α) (hp : ∀ p, 0 ≤ f p)
    (h₀ : 0 ≤ δ) (hd : δ ≤ 1) (i j : Fin (n+2)) :
    pair (C w i δ f) (X j (C w j δ f)) ≤ δ*(α*w.mass δ) := by
  let u := C w i δ f
  let v := C w j δ f
  have hu := C_good w hf i hd
  have hv := C_good w hf j hd
  have h : 2*pair u v ≤ pair u u + pair v v := by
    unfold pair
    rw [← integral_const_mul,← integral_add (hu.mul hu).int (hv.mul hv).int]
    refine integral_mono ((hu.mul hv).int.const_mul _) ((hu.mul hu).int.add (hv.mul hv).int)
      fun p => ?_
    change 2*(u p*v p) ≤ u p*u p + v p*v p
    linarith [sq_nonneg (u p-v p)]
  have hh : pair u v ≤ α*w.mass δ := by
    unfold u v at *
    rw [weighted_norm w hf hn hd,weighted_norm w hf hn hd] at h
    linarith
  refine le_trans (b := δ*pair u v) ?_ (mul_le_mul_of_nonneg_left hh h₀)
  unfold pair
  rw [← integral_const_mul]
  refine integral_mono (hu.mul (hv.X j)).int ((hu.mul hv).int.const_mul δ) fun p => ?_
  change u p * (p.2 j*v p) ≤ δ * (u p*v p)
  by_cases hx : p.2 j ∈ Icc (0:ℝ) δ
  · have hp' : 0 ≤ u p*v p := mul_nonneg (C_pos w hp i δ p) (C_pos w hp j δ p)
    linarith [mul_le_mul_of_nonneg_right hx.2 hp']
  · simp [v,C,hx]

lemma weighted_balance (hf : Good 3 f) (hn : pair f f = α) (hp : ∀ p, 0 ≤ f p)
    (hr : pair f (R f) ≤ A*α) (he : Top T f) (hd : δ ≤ 1)
    {d : ℝ} (h : 0 ≤ d) (i : Fin (n+2)) :
    -(d*(α*w.first δ + w.mass δ*(A*α)) + T*(α*w.first δ)) ≤
      balance (T+d) (C w i δ f) (C w i δ f) := by
  have hk : 0 ≤ pair (C w i δ f) (K i (C w i δ f)) :=
    integral_nonneg fun p => mul_nonneg (C_pos w hp i δ p) (K_nonneg i (C_pos w hp i δ) p)
  have hl := pair_RC w hf (C_good w hf i hd) hd i
  have h₁ := HC_loss w hf he (C_good w hf i hd) hd i
  rw [weighted_first w hf hn hd,weighted_diag] at hl
  have hm : pair (R f) (fun p => w.mass δ * f p) = w.mass δ * pair f (R f) := by
    rw [swap_pair];unfold pair;simp_rw [mul_assoc,integral_const_mul]
  rw [hm] at hl
  rw [weighted_first w hf hn hd] at h₁
  have hw : 0 ≤ w.mass δ := integral_nonneg fun _ => sq_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hw) h
  unfold balance
  linarith [congrArg (d * ·) hl]

lemma weighted_off_diag (hf : Good 3 f) (hn : pair f f = α) (hp : ∀ p, 0 ≤ f p)
    (he : Top T f) (h₀ : 0 ≤ δ) (hd : δ ≤ 1) {v : State n} (hw : ∀ j, D w j δ f = v)
    {d : ℝ} (h : 0 ≤ d) {i j : Fin (n+2)} (hij : i ≠ j) :
    (T-Mk_val n-d)*pair v (R v) - 2*δ*(α*w.mass δ)*d ≤
      balance (T+d) (C w i δ f) (C w j δ f) := by
  have aux (i j : Fin (n+2)) (hij : i ≠ j) : ∃ c, j.succAbove c = i := by
    revert hij
    refine j.succAboveCases ?_ ?_ i
    · exact fun h => (h rfl).elim
    · exact fun c _ => ⟨c,rfl⟩
  obtain ⟨a,ha⟩ := aux j i hij.symm
  obtain ⟨c,hc⟩ := aux i j hij
  have h₁ := cross_gain w hf he hd ha hc
  have h₂ := cross_radius w hf hd ha hc
  rw [hw,hw] at h₁ h₂
  have hx := weighted_cross w hf hn hp h₀ hd j i
  rw [swap_pair] at hx
  have hr : pair (C w i δ f) (R (C w j δ f)) ≤ pair v (R v)+2*δ*(α*w.mass δ) := by
    linarith [weighted_cross w hf hn hp h₀ hd i j]
  have hh : pair v (H v) ≤ Mk_val n*pair v (R v) := by
    cases n with
    | zero =>
      have hz : H v = fun _ => 0 := by ext; simp [H]
      simp [hz,Mk_val,pair]
    | succ n => exact H_upper (show Good 3 v from hw a ▸ D_good w hf a δ)
  unfold balance
  linarith [mul_le_mul_of_nonneg_left hr h]

theorem weighted_sectors (hf : Good 3 f) (hn : pair f f = α) (hp : ∀ p, 0 ≤ f p)
    (hr : pair f (R f) ≤ A*α) (he : Top T f) (h₀ : 0 ≤ δ) (hd : δ ≤ 1)
    {v : State n} (hw : ∀ j,D w j δ f = v) {d : ℝ} (h : 0 ≤ d) (heq : T+d = Mk_val (n+2)) :
    ((n:ℝ)+1)*(T-Mk_val n-d)*pair v (R v) ≤
      d*(α*w.first δ + w.mass δ*(A*α)) + T*(α*w.first δ) +
      ((n:ℝ)+1)*2*δ*(α*w.mass δ)*d := by
  let F := fun i => C w i δ f
  let a := -(d*(α*w.first δ + w.mass δ*(A*α)) + T*(α*w.first δ))
  let c := (T-Mk_val n-d)*pair v (R v) - 2*δ*(α*w.mass δ)*d
  have hF (i) : Good (3+1) (F i) := C_good w hf i hd
  have hl (i : Fin (n+2)) : a + ((n:ℝ)+1)*c ≤ ∑ j,balance (T+d) (F i) (F j) := by
    rw [Fin.sum_univ_succAbove _ i]
    refine add_le_add (weighted_balance w hf hn hp hr he hd h i) ?_
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      weighted_off_diag w hf hn hp he h₀ hd hw h (i.ne_succAbove j))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_succ] using hle
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [balance_sum _ hF,balance,heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh
  have hu := H_upper (Good.sum Finset.univ hF)
  have hneg : a + ((n:ℝ)+1)*c ≤ 0 :=
    nonpos_of_mul_nonpos_right (hh.trans (sub_nonpos.mpr hu)) (by positivity)
  unfold a c at hneg
  linarith

end
end MaynardTaoAnalytic.Fock
