module

public import MaynardTaoAnalytic.SlackControl
public import MaynardTaoAnalytic.ImplicitFormula

@[expose] public section

/-! Sharp adaptive rounding. Unlike the rough bound, this potential uses
the sum of the squares of the target masses. The slack estimate controls
the cost of extra trials after the final target is hit. -/
namespace MaynardTaoAnalytic
open Real Finset Filter Topology
open scoped Classical
variable {k : ℕ}

noncomputable def fifthFill (u : Fin k → ℝ) (S : Finset (Fin k)) (j : ℕ) : Fin (k+j) → ℝ :=
  Fin.append (fun i => if i ∈ S then 0 else u i) (fun _ : Fin j => (1/5:ℝ))

lemma fifthFill_nonneg {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (S : Finset (Fin k)) (j : ℕ) :
    ∀ i, 0 ≤ fifthFill u S j i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro l; rw [fifthFill, Fin.append_left]; split <;> [exact le_rfl; exact hu l]
  · intro l; rw [fifthFill, Fin.append_right]; norm_num

lemma fifthFill_succ (u : Fin k → ℝ) (S : Finset (Fin k)) (j : ℕ) :
    fifthFill u S (j+1) = Fin.snoc (fifthFill u S j) (1/5:ℝ) := by
  have he : (fun _ : Fin (j+1) => (1/5:ℝ)) =
      Fin.snoc (α := fun _ => ℝ) (fun _ : Fin j => (1/5:ℝ)) (1/5:ℝ) := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  unfold fifthFill; rw [he, Fin.append_snoc]

private lemma fifthFill_success {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    {S : Finset (Fin k)} {i : Fin k} (hi : i ∈ S) (j : ℕ) :
    M_var_any (Fin.snoc (fifthFill u S j) (u i)) = M_var_any (fifthFill u (S.erase i) j) := by
  let a := (Fin.castAdd j i).castSucc
  let σ := Equiv.swap a (Fin.last (k+j))
  have he : Fin.snoc (α := fun _ => ℝ) (fifthFill u S j) (u i) =
      Fin.snoc (α := fun _ => ℝ) (fifthFill u (S.erase i) j) 0 ∘ σ := by
    ext l
    refine Fin.lastCases ?_ ?_ l
    · simp [σ, a, fifthFill]
    · intro m
      rw [Fin.snoc_castSucc, Function.comp_apply]
      by_cases h : m = Fin.castAdd j i
      · subst m; simp [σ, a, fifthFill, hi]
      · have hne : m.castSucc ≠ a := fun e => h (Fin.castSucc_injective _ e)
        rw [show σ m.castSucc = m.castSucc from Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _),
          Fin.snoc_castSucc]
        revert h
        refine Fin.addCases ?_ ?_ m
        · intro x hx
          have hxi : x ≠ i := fun e => hx (by rw [e])
          simp [fifthFill, hxi]
        · intro x _; simp [fifthFill]
  have hv := fifthFill_nonneg hu (S.erase i) j
  rw [he, M_var_any_perm (Fin.lastCases (by simp) (fun l => by simpa using hv l)),
    M_var_any_snoc_zero hv]


private lemma fifth_surplus {T : ℝ} (ht : 2 ≤ T) {u : Fin k → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (j : ℕ) (hm : (∑ i, weightMass (T+1) (u i)) + j*weightMass T (1/5) ≤ 100) :
    max 0 (M_var_any (fifthFill u ∅ j)-T) ≤ max 0 (M_var_any u-T) + 54*(j*weightMass T (1/5)) := by
  induction j with
  | zero =>
    have h0 : (fun _ : Fin 0 => (1/5:ℝ)) = fun _ => 0 := funext fun l => l.elim0
    rw [fifthFill, h0]; simp [M_var_any_append_zero hu]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hm
    have hp := weightMass_nonneg T (1/5)
    have hpu := weightMass_antitone (by linarith : T ≤ T+1) (1/5)
    have hm' : (∑ i, weightMass (T+1) (fifthFill u ∅ j i)) + weightMass (T+1) (1/5) ≤ 100 := by
      rw [Fin.sum_univ_add]
      simp only [fifthFill, Fin.append_left, Fin.append_right, notMem_empty, ↓reduceIte, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hpu (Nat.cast_nonneg (α := ℝ) j)]
    have h1 (i) : fifthFill u ∅ j i ≤ 1 := by
      refine Fin.addCases ?_ ?_ i <;> intro q <;> simp [fifthFill, hu1]; norm_num
    rw [fifthFill_succ, Nat.cast_succ]
    refine (slack_excess_step ht (by norm_num) (by norm_num) (fifthFill_nonneg hu ∅ j) h1 hm').trans ?_
    linarith [ih (by linarith)]

theorem adaptive_variance_bound {T : ℝ} (ht : 2 ≤ T)
    {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (S : Finset (Fin k)) (hs : ∀ i ∈ S, 1/5 ≤ u i) (j : ℕ)
    (hm : (∑ i, weightMass (T+1) (u i)) + j*weightMass T (1/5) ≤ 100)
    {d : ℝ} (hd : 0 < d) :
    let p := weightMass T (1/5)
    let L := ∑ i ∈ S, weightMass T (u i)
    let V := ∑ i ∈ S, (weightMass T (u i))^2
    max 0 (M_var_any (fifthFill u S j) - T) ≤ max 0 (M_var_any u - T) +
      54/(2*d) * (((j:ℝ)*p-L)^2 + V + d^2) := by
  intro p
  have ht0 : 0 < T := by linarith
  have hp : 0 < p := by unfold p weightMass; norm_num; positivity
  let C := 54 / (2*d)
  have hc : 0 < C := by unfold C; positivity
  induction j generalizing S with
  | zero =>
    intro L V
    have hv : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
    have hle : M_var_any (fifthFill u S 0) ≤ M_var_any u := by
      have hz : (fun _ : Fin 0 => (1/5:ℝ)) = fun _ => 0 := funext fun i => i.elim0
      unfold fifthFill
      rw [hz, M_var_any_append_zero (by intro i; split <;> [exact le_rfl; exact hu i])]
      apply M_var_any_mono
      · intro i; split <;> [exact le_rfl; exact hu i]
      · intro i; split <;> [exact hu i; exact le_rfl]
    exact (max_le_max le_rfl (sub_le_sub hle le_rfl)).trans (le_add_of_nonneg_right (by positivity))
  | succ j ih =>
    intro L V
    rw [fifthFill_succ, Nat.cast_succ]
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩

    · rw [← fifthFill_succ]
      refine (fifth_surplus ht hu hu1 (j+1) hm).trans (add_le_add le_rfl ?_)
      simp only [L, V, sum_empty, sub_zero, add_zero, Nat.cast_succ]
      have hq := mul_le_mul_of_nonneg_left (sq_nonneg (((j:ℝ)+1)*p-d)) hc.le
      have he : C * (2*d) = 54 := by unfold C; field_simp
      change 54 * (((j:ℝ)+1)*p) ≤ C * _
      linarith only [hq, congrArg (fun z => z * (((j:ℝ)+1)*p)) he]
    · let q := weightMass T (u i)
      have hui : 0 < u i := lt_of_lt_of_le (by norm_num) (hs i hi)
      have hq : 0 < q := by unfold q weightMass; rw [ite_eq_left hui]; exact exp_pos _
      have hpq : p ≤ q := by
        unfold p q weightMass
        rw [ite_eq_left (by norm_num : (0:ℝ) < 1/5), ite_eq_left hui, exp_le_exp, neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left ht0.le (by norm_num) (hs i hi))
      have ht' := scaled_threshold_interpolation (fifthFill_nonneg hu S j)
        (by norm_num : (0:ℝ) < 1/5) (hs i hi) ht0.le
      dsimp only at ht'
      rw [← mass_ratio (by norm_num : (0:ℝ) < 1/5) hui, fifthFill_success hu hi] at ht'
      have hm' : (∑ i, weightMass (T+1) (u i)) + j*weightMass T (1/5) ≤ 100 := by
        rw [Nat.cast_succ] at hm
        unfold p at hp
        linarith
      have hi' := ih (S.erase i) (fun l hl => hs l (mem_of_mem_erase hl)) hm'
      have he : (∑ l ∈ S.erase i, weightMass T (u l)) = L-q :=
        eq_sub_of_add_eq (sum_erase_add _ _ hi)
      have he' : (∑ l ∈ S.erase i, (weightMass T (u l))^2) = V-q^2 :=
        eq_sub_of_add_eq (sum_erase_add _ _ hi)
      dsimp only at hi'; rw [he, he'] at hi'
      refine ht'.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih S hs hm') (sub_nonneg.mpr ((div_le_one hq).mpr hpq)))
        (mul_le_mul_of_nonneg_left hi' (div_nonneg hp.le hq.le))).trans ?_)

      change (1-p/q)*(_ + C*(((j:ℝ)*p-L)^2+V+d^2)) +
        (p/q)*(_ + C*(((j:ℝ)*p-(L-q))^2+(V-q^2)+d^2)) ≤ _ + C*((((j:ℝ)+1)*p-L)^2+V+d^2)
      apply le_of_sub_nonneg
      convert mul_nonneg hc.le (sq_nonneg p) using 1
      field_simp; ring

end MaynardTaoAnalytic
