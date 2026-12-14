module

public import MaynardTaoAnalytic.WeightRounding

@[expose] public section

/-! A finite comparison for adaptive threshold rounding (Paper IV, Section 3).
Missing coordinates are filled one at a time. The quadratic error depends on the
total mass of the remaining targets, independently of the ambient dimension. -/
namespace MaynardTaoAnalytic
open Real Set Finset
open scoped Classical

noncomputable def weightMass (T x : ℝ) := if 0 < x then exp (-T/x) else 0

lemma weightMass_nonneg (T x : ℝ) : 0 ≤ weightMass T x := by
  unfold weightMass; split <;> [exact (exp_pos _).le; exact le_rfl]

lemma weightMass_le {T x : ℝ} (hT : 0 ≤ T) (hx : x ≤ 1) : weightMass T x ≤ exp (-T) := by
  unfold weightMass
  split_ifs with h
  · rw [exp_le_exp, neg_div, neg_le_neg_iff]
    exact le_div_iff₀ h |>.mpr (mul_le_of_le_one_right hT hx)
  · exact (exp_pos _).le

lemma mass_ratio {T x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    weightMass T x / weightMass T y = exp (-T * (1/x - 1/y)) := by
  rw [weightMass, weightMass, ite_eq_left hx, ite_eq_left hy, ← exp_sub]
  congr 1; ring

variable {k : ℕ}

/-- A single added coordinate contributes at most e T exp(-T/b) to threshold excess. -/
lemma excess_step {T b : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    max 0 (M_var_any (Fin.snoc u b) - T) ≤
      max 0 (M_var_any u - T) + exp 1 * T * weightMass T b := by
  have ht := hb.trans_le hbT
  have h := scaled_threshold_interpolation hu hb hbT ht.le
  let p := exp (-T * (1/b - 1/T))
  have he : p = exp 1 * weightMass T b := by
    rw [weightMass, ite_eq_left hb, ← exp_add]
    unfold p; congr 1; field_simp; ring
  have hsum : M_var_any (Fin.snoc u T) ≤ M_var_any u + T := by
    let v := Fin.snoc (α := fun _ => ℝ) (fun _ : Fin k => (0:ℝ)) T
    have hv : M_var_any v ≤ T := by
      refine (M_var_any_le_sum (u := v) (by
        intro i; refine Fin.lastCases ?_ ?_ i <;> simp [v, ht.le])).trans ?_
      simp [v, Fin.sum_univ_castSucc]
    have hadd : Fin.snoc (α := fun _ => ℝ) u T = Fin.snoc (α := fun _ => ℝ) u 0 + v := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [v]
    rw [hadd]
    exact (M_var_any_add_le _ _).trans (add_le_add (M_var_any_snoc_zero hu).le hv)
  have hm : max 0 (M_var_any (Fin.snoc u T) - T) ≤ max 0 (M_var_any u - T) + T := by
    apply max_le (by positivity); linarith [le_max_right (0:ℝ) (M_var_any u-T)]
  refine h.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ p from (exp_pos _).le)
  unfold p at hmul he
  rw [he] at hmul ⊢
  linarith

noncomputable def halfFill (u : Fin k → ℝ) (S : Finset (Fin k)) (j : ℕ) : Fin (k+j) → ℝ :=
  Fin.append (fun i => if i ∈ S then 0 else u i) (fun _ : Fin j => (1/2:ℝ))

lemma halfFill_nonneg {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (S : Finset (Fin k)) (j : ℕ) :
    ∀ i, 0 ≤ halfFill u S j i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro l; rw [halfFill, Fin.append_left]; split <;> [exact le_rfl; exact hu l]
  · intro l; rw [halfFill, Fin.append_right]; norm_num

lemma halfFill_succ (u : Fin k → ℝ) (S : Finset (Fin k)) (j : ℕ) :
    halfFill u S (j+1) = Fin.snoc (halfFill u S j) (1/2:ℝ) := by
  have he : (fun _ : Fin (j+1) => (1/2:ℝ)) =
      Fin.snoc (α := fun _ => ℝ) (fun _ : Fin j => (1/2:ℝ)) (1/2:ℝ) := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  unfold halfFill; rw [he, Fin.append_snoc]

private lemma halfFill_success {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    {S : Finset (Fin k)} {i : Fin k} (hi : i ∈ S) (j : ℕ) :
    M_var_any (Fin.snoc (halfFill u S j) (u i)) = M_var_any (halfFill u (S.erase i) j) := by
  let a := (Fin.castAdd j i).castSucc
  let σ := Equiv.swap a (Fin.last (k+j))
  have he : Fin.snoc (α := fun _ => ℝ) (halfFill u S j) (u i) =
      Fin.snoc (α := fun _ => ℝ) (halfFill u (S.erase i) j) 0 ∘ σ := by
    ext l
    refine Fin.lastCases ?_ ?_ l
    · simp [σ, a, halfFill]
    · intro m
      rw [Fin.snoc_castSucc, Function.comp_apply]
      by_cases h : m = Fin.castAdd j i
      · subst m; simp [σ, a, halfFill, hi]
      · have hne : m.castSucc ≠ a := fun e => h (Fin.castSucc_injective _ e)
        rw [show σ m.castSucc = m.castSucc from Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _),
          Fin.snoc_castSucc]
        revert h
        refine Fin.addCases ?_ ?_ m
        · intro x hx
          have hxi : x ≠ i := fun e => hx (by rw [e])
          simp [halfFill, hxi]
        · intro x _; simp [halfFill]
  have hv := halfFill_nonneg hu (S.erase i) j
  rw [he, M_var_any_perm (Fin.lastCases (by simp) (fun l => by simpa using hv l)),
    M_var_any_snoc_zero hv]

private lemma adaptive_quadratic {A p q d x : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (ha : q ≤ A) (L : ℝ) :
    (1-p/q)*((x-p)^2 + A*L + d^2) +
      (p/q)*((x-p+q)^2 + A*(L-q) + d^2) ≤ x^2 + A*L + d^2 := by
  apply le_of_sub_nonneg
  convert add_nonneg (sq_nonneg p) (mul_nonneg hp (sub_nonneg.mpr ha)) using 1
  field_simp; ring

/-- Adaptive comparison with j copies of 1/2 in place of the weights indexed by S. -/
theorem adaptive_half_rounding {T : ℝ} (ht : 1 ≤ T)
    {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (S : Finset (Fin k)) (hs : ∀ i ∈ S, 1/2 ≤ u i) (j : ℕ) {d : ℝ} (hd : 0 < d) :
    let p := weightMass T (1/2)
    let L := ∑ i ∈ S, weightMass T (u i)
    max 0 (M_var_any (halfFill u S j) - T) ≤ max 0 (M_var_any u - T) +
      exp 1 * T / (2*d) * (((j:ℝ)*p-L)^2 + exp (-T)*L + d^2) := by
  intro p
  have ht0 : 0 < T := by linarith
  have hp : 0 < p := by unfold p weightMass; norm_num; positivity
  let C := exp 1 * T / (2*d)
  have hc : 0 < C := by unfold C; positivity
  induction j generalizing S with
  | zero =>
    intro L
    have hl : 0 ≤ L := sum_nonneg fun _ _ => weightMass_nonneg _ _
    have hle : M_var_any (halfFill u S 0) ≤ M_var_any u := by
      have hz : (fun _ : Fin 0 => (1/2:ℝ)) = fun _ => 0 := funext fun i => i.elim0
      unfold halfFill
      rw [hz, M_var_any_append_zero (by intro i; split <;> [exact le_rfl; exact hu i])]
      apply M_var_any_mono
      · intro i; split <;> [exact le_rfl; exact hu i]
      · intro i; split <;> [exact hu i; exact le_rfl]
    exact (max_le_max le_rfl (sub_le_sub hle le_rfl)).trans (le_add_of_nonneg_right (by positivity))
  | succ j ih =>
    intro L
    rw [halfFill_succ, Nat.cast_succ]
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have hlin (m : ℕ) : max 0 (M_var_any (halfFill u ∅ m) - T) ≤
          max 0 (M_var_any u - T) + exp 1 * T * ((m:ℝ)*p) := by
        induction m with
        | zero =>
          have hz : (fun _ : Fin 0 => (1/2:ℝ)) = fun _ => 0 := funext fun l => l.elim0
          rw [halfFill, hz]
          simp [M_var_any_append_zero hu]
        | succ m ihm =>
          rw [halfFill_succ, Nat.cast_succ]
          refine (excess_step (by norm_num) (by linarith : (1/2:ℝ) ≤ T) (halfFill_nonneg hu ∅ m)).trans ?_
          unfold p at ihm ⊢
          linarith
      rw [← halfFill_succ]
      refine (hlin (j+1)).trans (add_le_add le_rfl ?_)
      simp only [L, sum_empty, sub_zero, mul_zero, add_zero, Nat.cast_succ]
      have hq := mul_le_mul_of_nonneg_left (sq_nonneg (((j:ℝ)+1)*p-d)) hc.le
      have he : C * (2*d) = exp 1 * T := by unfold C; field_simp
      change _ ≤ C * _
      linarith only [hq, congrArg (fun z => z * (((j:ℝ)+1)*p)) he]
    · let q := weightMass T (u i)
      have hui : 0 < u i := lt_of_lt_of_le (by norm_num) (hs i hi)
      have hq : 0 < q := by unfold q weightMass; rw [ite_eq_left hui]; exact exp_pos _
      have hpq : p ≤ q := by
        unfold p q weightMass
        rw [ite_eq_left (by norm_num : (0:ℝ) < 1/2), ite_eq_left hui, exp_le_exp, neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left ht0.le (by norm_num) (hs i hi))
      have ht' := scaled_threshold_interpolation (halfFill_nonneg hu S j)
        (by norm_num : (0:ℝ) < 1/2) (hs i hi) ht0.le
      dsimp only at ht'
      rw [← mass_ratio (by norm_num : (0:ℝ) < 1/2) hui, halfFill_success hu hi] at ht'
      have hi' := ih (S.erase i) (fun l hl => hs l (mem_of_mem_erase hl))
      have he : (∑ l ∈ S.erase i, weightMass T (u l)) = L-q :=
        eq_sub_of_add_eq (sum_erase_add _ _ hi)
      dsimp only at hi'; rw [he] at hi'
      refine ht'.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih S hs) (sub_nonneg.mpr ((div_le_one hq).mpr hpq)))
        (mul_le_mul_of_nonneg_left hi' (div_nonneg hp.le hq.le))).trans ?_)
      have ha := adaptive_quadratic (x := ((j:ℝ)+1)*p-L) (d := d) hp.le hq
        (weightMass_le ht0.le (hu1 i)) L
      rw [show ((j:ℝ)+1)*p-L-p = j*p-L by ring, show (j:ℝ)*p-L+q = j*p-(L-q) by ring] at ha
      linarith only [mul_le_mul_of_nonneg_left ha hc.le]

end MaynardTaoAnalytic
