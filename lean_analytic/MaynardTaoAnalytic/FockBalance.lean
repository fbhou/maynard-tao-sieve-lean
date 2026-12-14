module

public import MaynardTaoAnalytic.FockCross

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Diagonal and off-diagonal estimates in the created trial. -/
open Set
variable {n : ℕ} {δ T : ℝ} {f : State (n+1)}

lemma C_nonneg (hf : ∀ p, 0 ≤ f p) (i : Fin (n+2)) (δ : ℝ) (p : Space (n+2)) :
    0 ≤ C flat i δ f p := by
  unfold C
  by_cases h : p.2 i ∈ Icc (0:ℝ) δ <;> simp [h,hf,flat]

lemma C_norm (hf : Good 3 f) (hn : pair f f = 2) (h₀ : 0 ≤ δ) (hd : δ ≤ 1)
    (i : Fin (n+2)) : pair (C flat i δ f) (C flat i δ f) = 2*δ := by
  rw [create_adjoint flat i hf (C_good flat hf i hd) hd,DC_diag i h₀]
  unfold pair at *
  simp_rw [mul_left_comm (f _) δ,integral_const_mul,hn]
  ring

lemma C_pair (hf : Good 3 f) (hn : pair f f = 2) (h₀ : 0 ≤ δ) (hd : δ ≤ 1)
    (i j : Fin (n+2)) : pair (C flat i δ f) (C flat j δ f) ≤ 2*δ := by
  let u := C flat i δ f
  let v := C flat j δ f
  have hu := C_good flat hf i hd
  have hv := C_good flat hf j hd
  have h : 2*pair u v ≤ pair u u + pair v v := by
    unfold pair
    rw [← integral_const_mul,← integral_add (hu.mul hu).int (hv.mul hv).int]
    refine integral_mono ((hu.mul hv).int.const_mul _) ((hu.mul hu).int.add (hv.mul hv).int)
      fun p => ?_
    change 2*(u p*v p) ≤ u p*u p + v p*v p
    linarith [sq_nonneg (u p-v p)]
  unfold u v at h
  rw [C_norm hf hn h₀ hd,C_norm hf hn h₀ hd] at h
  linarith

lemma C_X_bound (hf : Good 3 f) (hn : pair f f = 2) (hp : ∀ p, 0 ≤ f p)
    (h₀ : 0 ≤ δ) (hd : δ ≤ 1) (i j : Fin (n+2)) :
    pair (C flat i δ f) (X j (C flat j δ f)) ≤ 2*δ^2 := by
  have hu := C_good flat hf i hd
  have hv := C_good flat hf j hd
  refine le_trans (b := δ*pair (C flat i δ f) (C flat j δ f)) ?_
    (by linarith [mul_le_mul_of_nonneg_left (C_pair hf hn h₀ hd i j) h₀])
  unfold pair
  rw [← integral_const_mul]
  refine integral_mono (hu.mul (hv.X j)).int ((hu.mul hv).int.const_mul δ) fun p => ?_
  change C flat i δ f p * (p.2 j*C flat j δ f p) ≤ δ * (C flat i δ f p*C flat j δ f p)
  by_cases h : p.2 j ∈ Icc (0:ℝ) δ
  · linarith [mul_le_mul_of_nonneg_right h.2 (mul_nonneg (C_nonneg hp i δ p) (C_nonneg hp j δ p))]
  · simp [C,h]

lemma C_R_bound (hf : Good 3 f) (hn : pair f f = 2) (h₀ : 0 ≤ δ) (hd : δ ≤ 1)
    (i : Fin (n+2)) : pair (C flat i δ f) (R (C flat i δ f)) ≤ 8*δ := by
  have hu := C_good flat hf i hd
  refine le_trans (b := (3+1)*pair (C flat i δ f) (C flat i δ f)) ?_ (by rw [C_norm hf hn h₀ hd];linarith)
  unfold pair
  rw [← integral_const_mul]
  refine integral_mono (hu.mul hu.R).int ((hu.mul hu).int.const_mul _) fun p => ?_
  change C flat i δ f p * (rad p*C flat i δ f p) ≤ (3+1)*(C flat i δ f p*C flat i δ f p)
  by_cases h : C flat i δ f p = 0
  · simp [h]
  linarith [mul_le_mul_of_nonneg_right (hu.supp _ h).2.2 (sq_nonneg (C flat i δ f p))]

def balance (m : ℝ) (u v : State n) := pair u (H v) - m * pair u (R v)

theorem diagonal_balance (hf : Good 3 f) (hn : pair f f = 2) (hp : ∀ p, 0 ≤ f p)
    (he : Top T f) (h₀ : 0 ≤ δ) (hd : δ ≤ 1) (hT : 0 ≤ T)
    {d : ℝ} (h : 0 ≤ d) (i : Fin (n+2)) :
    -(8*δ*d + 2*T*δ^2) ≤ balance (T+d) (C flat i δ f) (C flat i δ f) := by
  have hk : 0 ≤ pair (C flat i δ f) (K i (C flat i δ f)) :=
    integral_nonneg fun p => mul_nonneg (C_nonneg hp i δ p) (K_nonneg i (C_nonneg hp i δ) p)
  unfold balance
  linarith [HC_loss flat hf he (C_good flat hf i hd) hd i,
    mul_le_mul_of_nonneg_left (C_X_bound hf hn hp h₀ hd i i) hT,
    mul_le_mul_of_nonneg_left (C_R_bound hf hn h₀ hd i) h]

theorem off_diag_balance (hf : Good 3 f) (hn : pair f f = 2) (hp : ∀ p, 0 ≤ f p)
    (he : Top T f) (h₀ : 0 ≤ δ) (hd : δ ≤ 1)
    {w : State n} (hw : ∀ j,D flat j δ f = w) {d : ℝ} (h : 0 ≤ d)
    {i j : Fin (n+2)} (hij : i ≠ j) :
    (T-Mk_val n-d)*pair w (R w) - 4*δ^2*d ≤ balance (T+d) (C flat i δ f) (C flat j δ f) := by
  obtain ⟨a,ha⟩ : ∃ a, i.succAbove a = j := by
    revert hij;refine i.succAboveCases ?_ ?_ j
    · exact fun h => (h rfl).elim
    · exact fun a _ => ⟨a,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, j.succAbove c = i := by
    have aux : ∀ i : Fin (n+2), i ≠ j → ∃ c, j.succAbove c = i := by
      intro k;refine j.succAboveCases ?_ ?_ k
      · exact fun h => (h rfl).elim
      · exact fun c _ => ⟨c,rfl⟩
    exact aux i hij
  have h₁ := cross_gain flat hf he hd ha hc
  have h₂ := cross_radius flat hf hd ha hc
  rw [hw,hw] at h₁ h₂
  have hx := C_X_bound hf hn hp h₀ hd j i
  rw [swap_pair] at hx
  have hr : pair (C flat i δ f) (R (C flat j δ f)) ≤ pair w (R w)+4*δ^2 := by
    linarith [C_X_bound hf hn hp h₀ hd i j]
  have hh : pair w (H w) ≤ Mk_val n*pair w (R w) := by
    cases n with
    | zero =>
      have hz : H w = fun _ => 0 := by ext; simp [H]
      simp [hz,Mk_val,pair]
    | succ n => exact H_upper (show Good 3 w from hw a ▸ D_good flat hf a δ)
  unfold balance
  linarith [mul_le_mul_of_nonneg_left hr h]
lemma balance_sum {m : ℝ} {ι : Type} (I : Finset ι)
    {F : ι → State (n+2)} (h : ∀ i,Good (3+1) (F i)) :
    ∑ i ∈ I, ∑ j ∈ I, balance m (F i) (F j) =
      balance m (fun p => ∑ i ∈ I,F i p) (fun p => ∑ i ∈ I,F i p) := by
  let u := fun p => ∑ i ∈ I, F i p
  have hu : Good (3+1) u := Good.sum I h
  have hs (i) : ∑ j ∈ I, balance m (F i) (F j) = pair (F i) (H u)-m*pair (F i) (R u) := by
    rw [H_symm (h i) hu,pair_R,swap_pair (H _),swap_pair (R _)]
    unfold u
    rw [pair_sum (h i).H I h,pair_sum (h i).R I h,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [balance,H_symm (h i) (h j),pair_R,swap_pair (H _),swap_pair (R _)]
  rw [Finset.sum_congr rfl (fun i _ => hs i),Finset.sum_sub_distrib,← Finset.mul_sum,
    ← pair_sum hu.H I h,← pair_sum hu.R I h]
  rfl

theorem neighboring_sectors (hf : Good 3 f) (hn : pair f f = 2) (hp : ∀ p, 0 ≤ f p)
    (he : Top T f) (h₀ : 0 ≤ δ) (hd : δ ≤ 1) (hT : 0 ≤ T)
    {w : State n} (hw : ∀ j,D flat j δ f = w) {d : ℝ} (h : 0 ≤ d) (heq : T+d = Mk_val (n+2)) :
    ((n:ℝ)+1)*(T-Mk_val n-d)*pair w (R w) ≤
      8*δ*d + 2*T*δ^2 + ((n:ℝ)+1)*4*δ^2*d := by
  let F := fun i => C flat i δ f
  let a := -(8*δ*d + 2*T*δ^2)
  let c := (T-Mk_val n-d)*pair w (R w) - 4*δ^2*d
  have hF (i) : Good (3+1) (F i) := C_good flat hf i hd
  have hl (i : Fin (n+2)) : a + ((n:ℝ)+1)*c ≤ ∑ j,balance (T+d) (F i) (F j) := by
    rw [Fin.sum_univ_succAbove _ i]
    refine add_le_add (diagonal_balance hf hn hp he h₀ hd hT h i) ?_
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      off_diag_balance hf hn hp he h₀ hd hw h (i.ne_succAbove j))
    simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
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
