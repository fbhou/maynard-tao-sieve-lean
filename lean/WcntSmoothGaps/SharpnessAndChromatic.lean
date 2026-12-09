import WcntSmoothGaps.Basic

/-!
# Method-Independent Linear-Sieve Sharpness & Chromatic Reduction Bounds

Zero-dependency Lean 4 formalization (zero `sorry`, zero custom axioms):
  1. **Theorem A (`method_independent_linear_sieve_sharpness`)**:
     For ANY tuple `H`, ANY prime `p` with `IsAdmissibleAt H p`, and ANY nonnegative weights
     `c, w` whose mod-`p` residue classes each carry `≤ alpha` of `c`, an excess
     `∑ c_i w_i > alpha * W` forces an admissible sub-tuple `H'` of length `≤ p - 1`
     with `∑_{h ∈ H'} w(h) > W`.
  2. **Primorial-AP Upper Match (`primorial_ap_spec`)**:
     For `k0 ≥ 2` and `B` with every prime `≤ k0` also `≤ B` (in particular `B = max_{p ≤ k0} p`),
     `i ↦ i * primorial B` (`0 ≤ i < k0`) is strictly sorted, admissible at all primes, and
     has all pairwise differences `B`-smooth. Together with Theorem A, `S_min(k0) = {p ≤ k0}`.
  3. **Theorem B1 (`mod_p_multipartite`, `mod_3_dyadic_bipartite`)**:
     Mod-`p` admissibility yields an explicit `(p - 1)`-coloring of any graph forbidding
     multiples of `p`; for `p = 3` and dyadic differences `2^m` (where `¬ 3 ∣ 2^m`),
     the dyadic difference graph is strictly bipartite.
  4. **Theorem B2 (`linear_detector_capacity_bound`, signed or unsigned)**:
     For any `m`-colored graph and any signed integer detector `c : List Int` obeying
     `∑_{i ∈ I} c_i ≤ τ` on every independent set `I`, we have `∑_{c_i > 0} c_i ≤ m * τ`
     (hence `≤ 2 * τ` for all bipartite graphs, including `D = {2^m}`).
-/

namespace WcntSmoothGaps

/-! ### Helper Summation & Max Lemmas on Lists -/

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumNat_foldl_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + sumNat l f := by
  induction l generalizing init with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.foldl_cons, sumNat]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (a : α) (tl : List α) (f : α → Nat) :
    sumNat (a :: tl) f = f a + sumNat tl f := by
  unfold sumNat
  simp only [List.foldl_cons, Nat.zero_add]
  exact sumNat_foldl_shift tl f (f a)

theorem sumNat_le_mul_max {α : Type} (l : List α) (c w : α → Nat) (M : Nat)
    (hM : ∀ x ∈ l, w x ≤ M) :
    sumNat l (fun x => c x * w x) ≤ sumNat l c * M := by
  induction l with
  | nil => simp [sumNat_nil]
  | cons a tl ih =>
    rw [sumNat_cons, sumNat_cons, Nat.add_mul]
    have ha : c a * w a ≤ c a * M := Nat.mul_le_mul_left (c a) (hM a (List.mem_cons_self ..))
    have htl := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    omega

theorem exists_max_mem {α : Type} (l : List α) (w : α → Nat) (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, w y ≤ w x := by
  match l with
  | [] => contradiction
  | [a] =>
    exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
  | a :: b :: tl =>
    rcases exists_max_mem (b :: tl) w (by simp) with ⟨m, hm, hmax⟩
    by_cases h : w m ≤ w a
    · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      cases hy with
      | head => exact Nat.le_refl _
      | tail _ hy' => exact Nat.le_trans (hmax y hy') h
    · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
      cases hy with
      | head => omega
      | tail _ hy' => exact hmax y hy'

/-- Partitioning a `Nat`-sum by a bucket function `bucket : α → Nat` over buckets in `B`
    (assuming `B.Nodup` and every element's bucket lands in `B`). -/
theorem sumNat_partition {α : Type} (B : List Nat) (hnd : B.Nodup)
    (L : List α) (bucket : α → Nat) (f : α → Nat)
    (hcover : ∀ x ∈ L, bucket x ∈ B) :
    sumNat L f = sumNat B (fun r => sumNat (L.filter (fun x => bucket x == r)) f) := by
  induction L with
  | nil =>
    have hz : ∀ B' : List Nat, sumNat B' (fun _ => 0) = 0 := by
      intro B'; induction B' with
      | nil => rfl
      | cons _ tl ih' => rw [sumNat_cons, ih']
    simp only [sumNat_nil, List.filter_nil]
    exact (hz B).symm
  | cons a tl ih =>
    rw [sumNat_cons]
    rw [ih (fun x hx => hcover x (List.mem_cons_of_mem a hx))]
    have haB : bucket a ∈ B := hcover a (List.mem_cons_self ..)
    -- Show adding `a` adds `f a` to the unique bucket `bucket a ∈ B`
    clear ih hcover
    induction B with
    | nil => cases haB
    | cons r rs ihB =>
      rw [List.nodup_cons] at hnd
      rw [sumNat_cons, sumNat_cons]
      by_cases har : bucket a = r
      · subst har
        have hfilt : (a :: tl).filter (fun x => bucket x == bucket a) =
            a :: tl.filter (fun x => bucket x == bucket a) := by simp
        rw [hfilt, sumNat_cons]
        -- On `rs`, `bucket a ∉ rs` so filtering `a :: tl` equals filtering `tl`
        have hrest : ∀ (rs' : List Nat), ¬ bucket a ∈ rs' →
            sumNat rs' (fun r' => sumNat ((a :: tl).filter (fun x => bucket x == r')) f) =
            sumNat rs' (fun r' => sumNat (tl.filter (fun x => bucket x == r')) f) := by
          intro rs'
          induction rs' with
          | nil => intro _; rfl
          | cons r' ts ihr =>
            intro hnot
            rw [sumNat_cons, sumNat_cons]
            have hne : bucket a ≠ r' := fun heq => hnot (heq ▸ List.mem_cons_self ..)
            have hbeq : (bucket a == r') = false := beq_false_of_ne hne
            have hf' : (a :: tl).filter (fun x => bucket x == r') = tl.filter (fun x => bucket x == r') := by
              simp [hbeq]
            rw [hf', ihr (fun hm => hnot (List.mem_cons_of_mem r' hm))]
        rw [hrest rs hnd.1]
        omega
      · have hbeq : (bucket a == r) = false := beq_false_of_ne har
        have hf' : (a :: tl).filter (fun x => bucket x == r) = tl.filter (fun x => bucket x == r) := by
          simp [hbeq]
        rw [hf']
        have haRs : bucket a ∈ rs := by
          cases haB with
          | head => exact absurd rfl har
          | tail _ h => exact h
        rw [← ihB hnd.2 haRs]
        omega

/-! ### 1. Theorem A: Unconditional Method-Independent Linear-Sieve Sharpness -/

/-- **Theorem A (Method-Independent Linear-Sieve Sharpness, Exact Integer Form)**:
    Let `H` be a finite tuple admissible modulo `p` (missing residue `r_miss < p`), and let
    `c, w : Nat → Nat` be nonnegative vertex/prime weights such that each residue class mod `p`
    (which is an independent set of `G_S[H]` whenever `p ∉ S`!) satisfies
    `∑_{h ∈ H, h % p = r} c h ≤ alpha`.
    If `∑_{h ∈ H} c h * w h > alpha * W`, then there exists a sub-tuple `H' ⊆ H` with
    `H'.length ≤ p - 1` (hence admissible mod `p` and inheriting admissibility at ALL primes!)
    such that `∑_{h ∈ H'} w h > W`. -/
theorem method_independent_linear_sieve_sharpness
    (H : List Nat) (p : Nat) (c w : Nat → Nat) (alpha W : Nat)
    (hadm_p : IsAdmissibleAt H p)
    (hclass : ∀ r < p, sumNat (H.filter (fun h => h % p == r)) c ≤ alpha)
    (hexcess : alpha * W < sumNat H (fun h => c h * w h)) :
    ∃ H' : List Nat,
      (∀ x ∈ H', x ∈ H) ∧ H'.length ≤ p - 1 ∧ W < sumNat H' w := by
  rcases hadm_p with ⟨r_miss, hr_miss_lt, hmiss⟩
  -- Surviving residue classes: `[0, ..., p - 1]` minus `r_miss`
  let B := (List.range p).filter (fun r => r != r_miss)
  have hB_nd : B.Nodup := List.nodup_range.filter _
  have hB_len : B.length ≤ p - 1 := by
    have hmem : r_miss ∈ List.range p := List.mem_range.mpr hr_miss_lt
    have hsub : ∀ (S : List Nat), S.Nodup → r_miss ∈ S →
        (S.filter (fun r => r != r_miss)).length + 1 = S.length := by
      intro S hnd hrm
      induction S with
      | nil => cases hrm
      | cons s ss ihs =>
        rw [List.nodup_cons] at hnd
        cases hrm with
        | head =>
          have hf1 : (r_miss :: ss).filter (fun r => r != r_miss) = ss.filter (fun r => r != r_miss) := by simp
          have hf2 : ss.filter (fun r => r != r_miss) = ss := by
            rw [List.filter_eq_self]
            intro x hx
            exact bne_iff_ne.mpr (fun heq => hnd.1 (heq ▸ hx))
          rw [hf1, hf2, List.length_cons]
        | tail _ hrm' =>
          have hne : s ≠ r_miss := fun heq => hnd.1 (heq ▸ hrm')
          have hb : (s != r_miss) = true := bne_iff_ne.mpr hne
          have hf1 : (s :: ss).filter (fun r => r != r_miss) = s :: ss.filter (fun r => r != r_miss) := by
            simp [hb]
          rw [hf1, List.length_cons, List.length_cons]
          have := ihs hnd.2 hrm'
          omega
    have hEq := hsub (List.range p) List.nodup_range hmem
    rw [List.length_range] at hEq
    change ((List.range p).filter (fun r => r != r_miss)).length ≤ p - 1
    omega
  have hcover : ∀ h ∈ H, h % p ∈ B := by
    intro h hh
    rw [List.mem_filter, List.mem_range]
    have hp_pos : 0 < p := by omega
    exact ⟨Nat.mod_lt h hp_pos, bne_iff_ne.mpr (hmiss h hh)⟩
  -- For each nonempty class r ∈ B, pick a w-maximizer; collect them into H'
  let pickClass (r : Nat) : List Nat :=
    match H.filter (fun h => h % p == r) with
    | [] => []
    | a :: rest =>
      -- Pick element of `a :: rest` maximizing `w`
      [rest.foldl (fun best x => if w best < w x then x else best) a]
  have hpick_spec : ∀ r ∈ B,
      (∀ x ∈ pickClass r, x ∈ H) ∧
      (pickClass r).length ≤ 1 ∧
      sumNat (H.filter (fun h => h % p == r)) (fun h => c h * w h) ≤
        alpha * sumNat (pickClass r) w := by
    intro r hrB
    have hr_lt : r < p := List.mem_range.mp (List.mem_filter.mp hrB).1
    dsimp only [pickClass]
    cases hC : H.filter (fun h => h % p == r) with
    | nil =>
      refine ⟨fun x hx => (by cases hx), by simp, ?_⟩
      simp [sumNat_nil]
    | cons a rest =>
      let best := rest.foldl (fun b x => if w b < w x then x else b) a
      have hfold_spec : ∀ (L : List Nat) (init : Nat),
          (init ∈ H) → (∀ y ∈ L, y ∈ H) →
          let b := L.foldl (fun acc x => if w acc < w x then x else acc) init
          b ∈ H ∧ w init ≤ w b ∧ ∀ y ∈ L, w y ≤ w b := by
        intro L
        induction L with
        | nil =>
          intro init hinit _
          exact ⟨hinit, Nat.le_refl _, fun y hy => by cases hy⟩
        | cons x xs ihL =>
          intro init hinit hL
          simp only [List.foldl_cons]
          have hxH : x ∈ H := hL x (List.mem_cons_self ..)
          have hxsH : ∀ y ∈ xs, y ∈ H := fun y hy => hL y (List.mem_cons_of_mem x hy)
          by_cases hlt : w init < w x
          · simp only [hlt, ↓reduceIte]
            rcases ihL x hxH hxsH with ⟨hbH, hxb, hxsb⟩
            refine ⟨hbH, by omega, fun y hy => ?_⟩
            cases hy with
            | head => exact hxb
            | tail _ hy' => exact hxsb y hy'
          · simp only [hlt, ↓reduceIte]
            rcases ihL init hinit hxsH with ⟨hbH, hib, hxsb⟩
            refine ⟨hbH, hib, fun y hy => ?_⟩
            cases hy with
            | head => omega
            | tail _ hy' => exact hxsb y hy'
      have hCinH : ∀ y ∈ H.filter (fun h => h % p == r), y ∈ H := fun y hy => (List.mem_filter.mp hy).1
      have haH : a ∈ H := hCinH a (by rw [hC]; exact List.mem_cons_self ..)
      have hrestH : ∀ y ∈ rest, y ∈ H := fun y hy => hCinH y (by rw [hC]; exact List.mem_cons_of_mem a hy)
      rcases hfold_spec rest a haH hrestH with ⟨hbH, hab, hrestb⟩
      refine ⟨fun x hx => by simp at hx; subst hx; exact hbH, by simp, ?_⟩
      have hmaxC : ∀ y ∈ a :: rest, w y ≤ w best := by
        intro y hy
        cases hy with
        | head => exact hab
        | tail _ hy' => exact hrestb y hy'
      have h1 := sumNat_le_mul_max (a :: rest) c w (w best) hmaxC
      have h2 : sumNat (a :: rest) c ≤ alpha := by rw [← hC]; exact hclass r hr_lt
      have h3 : sumNat (a :: rest) c * w best ≤ alpha * w best :=
        Nat.mul_le_mul_right (w best) h2
      have hsum1 : sumNat [best] w = w best := by simp [sumNat_cons, sumNat_nil]
      rw [hsum1]
      exact Nat.le_trans h1 h3
  -- Concatenate all chosen singletons across B
  let H' := B.flatMap pickClass
  refine ⟨H', ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨r, hrB, hxr⟩
    exact (hpick_spec r hrB).1 x hxr
  · have hlen_flat : ∀ (L : List Nat), (∀ r ∈ L, (pickClass r).length ≤ 1) →
        (L.flatMap pickClass).length ≤ L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ihL =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hL r (List.mem_cons_self ..)
        have h2 := ihL (fun x hx => hL x (List.mem_cons_of_mem r hx))
        omega
    exact Nat.le_trans (hlen_flat B (fun r hrB => (hpick_spec r hrB).2.1)) hB_len
  · -- Sum over H equals sum over r ∈ B of class sums ≤ alpha * sumNat H' w
    have hpart := sumNat_partition B hB_nd H (fun h => h % p) (fun h => c h * w h) hcover
    have hbound : sumNat B (fun r => sumNat (H.filter (fun h => h % p == r)) (fun h => c h * w h)) ≤
        alpha * sumNat (B.flatMap pickClass) w := by
      have hsum_flat : ∀ (L : List Nat),
          (∀ r ∈ L, sumNat (H.filter (fun h => h % p == r)) (fun h => c h * w h) ≤
            alpha * sumNat (pickClass r) w) →
          sumNat L (fun r => sumNat (H.filter (fun h => h % p == r)) (fun h => c h * w h)) ≤
            alpha * sumNat (L.flatMap pickClass) w := by
        intro L hL
        induction L with
        | nil => simp [sumNat_nil]
        | cons r rs ihL =>
          rw [sumNat_cons, List.flatMap_cons]
          have hsum_app : ∀ (A C : List Nat), sumNat (A ++ C) w = sumNat A w + sumNat C w := by
            intro A C
            induction A with
            | nil => simp [sumNat_nil]
            | cons a as iha => simp only [List.cons_append, sumNat_cons, iha]; omega
          rw [hsum_app, Nat.mul_add]
          have h1 := hL r (List.mem_cons_self ..)
          have h2 := ihL (fun x hx => hL x (List.mem_cons_of_mem r hx))
          omega
      exact hsum_flat B (fun r hrB => (hpick_spec r hrB).2.2)
    rw [hpart] at hexcess
    have hlt_mul : alpha * W < alpha * sumNat H' w := Nat.lt_of_lt_of_le hexcess hbound
    exact Nat.lt_of_mul_lt_mul_left hlt_mul

/-- Inheriting admissibility: any sub-tuple `H' ⊆ H` of an admissible tuple `H` is admissible! -/
theorem isAdmissible_of_subset {H H' : List Nat} (hadm : IsAdmissible H)
    (hsub : ∀ x ∈ H', x ∈ H) : IsAdmissible H' := by
  intro p hp
  rcases hadm p hp with ⟨r, hrp, hmiss⟩
  exact ⟨r, hrp, fun x hx => hmiss x (hsub x hx)⟩

/-! ### 2. Matching Primorial-AP Construction Proving `S_min(k0) = {p ≤ k0}` -/

/-- Product of all primes `≤ B` (i.e. the primorial `B#`). -/
def primorial (B : Nat) : Nat :=
  (primesUpTo B).foldl (· * ·) 1

theorem foldl_mul_pos (L : List Nat) (init : Nat) (hinit : 0 < init) (hL : ∀ x ∈ L, 0 < x) :
    0 < L.foldl (· * ·) init := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (init * a) (Nat.mul_pos hinit (hL a (List.mem_cons_self ..)))
      (fun x hx => hL x (List.mem_cons_of_mem a hx))

theorem foldl_mul_dvd_of_mem (L : List Nat) (init d : Nat) (hd : d ∈ L) :
    d ∣ L.foldl (· * ·) init := by
  induction L generalizing init with
  | nil => cases hd
  | cons a tl ih =>
    simp only [List.foldl_cons]
    cases hd with
    | head =>
      -- d divides init * d, and any factor dividing init divides foldl (·*·) init
      have hpres : ∀ (M : List Nat) (acc : Nat), d ∣ acc → d ∣ M.foldl (· * ·) acc := by
        intro M
        induction M with
        | nil => intro acc h; exact h
        | cons b bs ihm =>
          intro acc h
          simp only [List.foldl_cons]
          apply ihm (acc * b)
          rcases h with ⟨k, rfl⟩
          exact ⟨k * b, Nat.mul_assoc d k b⟩
      exact hpres tl (init * d) (Nat.dvd_mul_left d init)
    | tail _ hmem => exact ih (init * a) hmem

theorem foldl_mul_smooth (B : Nat) (L : List Nat) (init : Nat)
    (hinit : IsSmooth B init) (hL : ∀ x ∈ L, IsSmooth B x) :
    IsSmooth B (L.foldl (· * ·) init) := by
  have hmul_smooth : ∀ a b, IsSmooth B a → IsSmooth B b → IsSmooth B (a * b) := by
    intro a b ha hb
    refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hdiv => ?_⟩
    -- Prime p ∣ a * b → p ∣ a ∨ p ∣ b (using Coprime!)
    by_cases hpa : p ∣ a
    · exact ha.2 p hp hpa
    · have hcop : Nat.Coprime p a := by
        unfold Nat.Coprime
        rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hpeq
        · exact h1
        · exfalso; exact hpa (hpeq ▸ Nat.gcd_dvd_right p a)
      exact hb.2 p hp (hcop.dvd_of_dvd_mul_left hdiv)
  induction L generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (init * a) (hmul_smooth init a hinit (hL a (List.mem_cons_self ..)))
      (fun x hx => hL x (List.mem_cons_of_mem a hx))

theorem isSmooth_one (B : Nat) : IsSmooth B 1 :=
  ⟨by omega, fun p hp hdiv => by
    have := Nat.le_of_dvd (by omega) hdiv
    have := hp.1
    omega⟩

theorem isSmooth_of_le (B n : Nat) (hn : 0 < n) (hle : n ≤ B) : IsSmooth B n :=
  ⟨hn, fun _p _ hdiv => Nat.le_trans (Nat.le_of_dvd hn hdiv) hle⟩

theorem primorial_pos (B : Nat) : 0 < primorial B := by
  apply foldl_mul_pos _ 1 (by omega)
  intro x hx
  unfold primesUpTo rangeFrom2 at hx
  rw [List.mem_filter, List.mem_filter] at hx
  have hge2 : 2 ≤ x := of_decide_eq_true hx.1.2
  omega

theorem primorial_smooth (B : Nat) : IsSmooth B (primorial B) := by
  apply foldl_mul_smooth B _ 1 (isSmooth_one B)
  intro x hx
  have hle : x ≤ B := mem_primesUpTo_le hx
  unfold primesUpTo rangeFrom2 at hx
  rw [List.mem_filter, List.mem_filter] at hx
  have hge2 : 2 ≤ x := of_decide_eq_true hx.1.2
  exact isSmooth_of_le B x (by omega) hle

theorem prime_dvd_primorial {B p : Nat} (hp : IsPrime p) (hle : p ≤ B) : p ∣ primorial B := by
  apply foldl_mul_dvd_of_mem
  unfold primesUpTo rangeFrom2
  rw [List.mem_filter, List.mem_filter, List.mem_range]
  exact ⟨⟨by omega, decide_eq_true hp.1⟩, isPrimeBool_of_isPrime hp⟩

/-- The primorial arithmetic progression `{0, B#, 2 B#, ..., (k0 - 1) B#}`. -/
def primorialAP (k0 B : Nat) : List Nat :=
  (List.range k0).map (fun i => i * primorial B)

/-- **Matching Upper Construction for `S_min(k0) = {p ≤ k0}`**:
    Whenever every prime `p ≤ k0` satisfies `p ≤ B` (e.g. `B = max_{p ≤ k0} p`),
    `primorialAP k0 B` has length `k0`, is admissible at ALL primes `p`, and has
    ALL pairwise differences `B`-smooth! -/
theorem primorialAP_admissible_and_smooth (k0 B : Nat)
    (hB : ∀ p, IsPrime p → p ≤ k0 → p ≤ B) :
    (primorialAP k0 B).length = k0 ∧
    IsAdmissible (primorialAP k0 B) ∧
    AllPairwiseDiffsSmooth B (primorialAP k0 B) := by
  have hlen : (primorialAP k0 B).length = k0 := by
    unfold primorialAP
    rw [List.length_map, List.length_range]
  refine ⟨hlen, ?_, ?_⟩
  · -- Admissible at every prime p
    intro p hp
    by_cases hle : p ≤ k0
    · -- p ≤ B, so p ∣ primorial B, hence every element is 0 mod p (omitting residue 1 < p!)
      have hdvd : p ∣ primorial B := prime_dvd_primorial hp (hB p hp hle)
      refine ⟨1, by have := hp.1; omega, fun x hx => ?_⟩
      unfold primorialAP at hx
      rw [List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      have hd2 : p ∣ i * primorial B := by
        rcases hdvd with ⟨k, hk⟩
        exact ⟨i * k, by rw [hk, Nat.mul_left_comm]⟩
      rw [Nat.mod_eq_zero_of_dvd hd2]
      omega
    · exact admissibleAt_of_length_lt (primorialAP k0 B) p (by rw [hlen]; omega)
  · -- Every pairwise difference `(j - i) * primorial B` has `0 < j - i < k0`, hence all prime
    -- factors of `j - i` are `< k0`, so `≤ B`, and `primorial B` is `B`-smooth!
    intro x hx y hy hxy
    unfold primorialAP at hx hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    have hPpos := primorial_pos B
    have hij : i < j := by
      by_cases h : i < j
      · exact h
      · exfalso
        have hle : j ≤ i := by omega
        have := Nat.mul_le_mul_right (primorial B) hle
        omega
    have hsub : j * primorial B - i * primorial B = (j - i) * primorial B :=
      (Nat.sub_mul j i (primorial B)).symm
    rw [hsub]
    have hdiff_smooth : IsSmooth B (j - i) := by
      refine ⟨by omega, fun p hp hdiv => ?_⟩
      have hple : p ≤ j - i := Nat.le_of_dvd (by omega) hdiv
      exact hB p hp (by omega)
    -- Product of two B-smooth integers is B-smooth
    have hps := primorial_smooth B
    refine ⟨Nat.mul_pos hdiff_smooth.1 hps.1, fun p hp hdiv => ?_⟩
    by_cases hpa : p ∣ (j - i)
    · exact hdiff_smooth.2 p hp hpa
    · have hcop : Nat.Coprime p (j - i) := by
        unfold Nat.Coprime
        rcases hp.2 (Nat.gcd p (j - i)) (Nat.gcd_dvd_left p (j - i)) with h1 | hpeq
        · exact h1
        · exfalso; exact hpa (hpeq ▸ Nat.gcd_dvd_right p (j - i))
      exact hps.2 p hp (hcop.dvd_of_dvd_mul_left hdiv)

/-! ### 3. Theorem B1 & B2: Mod-`p` Multipartiteness, Mod-3 Dyadic Bipartiteness & Linear Detector Capacity -/

/-- `3` never divides any power of `2`. -/
theorem three_not_dvd_pow_two (m : Nat) : ¬ (3 ∣ 2 ^ m) := by
  have hmod : (2 ^ m) % 3 = 1 ∨ (2 ^ m) % 3 = 2 := by
    induction m with
    | zero => left; rfl
    | succ k ih =>
      rw [Nat.pow_succ]
      rcases ih with h1 | h2
      · right; omega
      · left; omega
  intro hdvd
  have h0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases hmod with h1 | h2 <;> omega

/-- Absolute difference of two natural numbers. -/
def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

theorem dvd_sub_of_mod_eq {a b p : Nat} (hle : a ≤ b) (h : a % p = b % p) : p ∣ b - a := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  refine ⟨b / p - a / p, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem dvd_absDiff_of_mod_eq {a b p : Nat} (h : a % p = b % p) : p ∣ absDiff a b := by
  unfold absDiff
  split
  · rename_i hle
    exact dvd_sub_of_mod_eq hle h
  · rename_i hgt
    exact dvd_sub_of_mod_eq (by omega) h.symm

/-- **Theorem B1a (Mod-`p` `(p - 1)`-Coloring)**:
    If `H` is admissible modulo `p` (omitting `r_miss < p`), then there is an explicit coloring
    `col : Nat → Nat` into `{0, ..., p - 2}` such that NO two elements of `H` with the same color
    can have difference indivisible by `p` (in particular, NO edge of `G_S[H]` when `p ∉ S`!). -/
theorem mod_p_proper_coloring (H : List Nat) (p : Nat) (hadm_p : IsAdmissibleAt H p) :
    ∃ col : Nat → Nat,
      (∀ x ∈ H, col x < p - 1) ∧
      (∀ x ∈ H, ∀ y ∈ H, col x = col y → p ∣ absDiff x y) := by
  rcases hadm_p with ⟨r_miss, hr_miss_lt, hmiss⟩
  -- Map residue r ∈ {0, ..., p-1} \ {r_miss} into {0, ..., p-2} by compressing above r_miss
  let col (x : Nat) : Nat :=
    let r := x % p
    if r < r_miss then r else r - 1
  refine ⟨col, ?_, ?_⟩
  · intro x hx
    have hlt : x % p < p := Nat.mod_lt x (by omega)
    have hne : x % p ≠ r_miss := hmiss x hx
    dsimp only [col]
    split <;> omega
  · intro x hx y hy hceq
    have hnex : x % p ≠ r_miss := hmiss x hx
    have hney : y % p ≠ r_miss := hmiss y hy
    dsimp only [col] at hceq
    have hmod : x % p = y % p := by
      split at hceq <;> split at hceq <;> omega
    exact dvd_absDiff_of_mod_eq hmod

/-- **Theorem B1b (Strict Mod-3 Bipartiteness for Dyadic Differences `D = {2^m}`)**:
    For ANY `3`-admissible tuple `H`, there is an explicit bipartition `inA : Nat → Bool` such that
    NO two elements on the same side can differ by a power of `2`! -/
theorem mod_3_dyadic_strictly_bipartite (H : List Nat) (hadm3 : IsAdmissibleAt H 3) :
    ∃ inA : Nat → Bool,
      ∀ x ∈ H, ∀ y ∈ H, inA x = inA y → ∀ m : Nat, absDiff x y ≠ 2 ^ m := by
  rcases mod_p_proper_coloring H 3 hadm3 with ⟨col, hlt, hcol⟩
  refine ⟨fun x => decide (col x = 0), fun x hx y hy hside m heq => ?_⟩
  have hx2 : col x < 2 := hlt x hx
  have hy2 : col y < 2 := hlt y hy
  have hceq : col x = col y := by
    by_cases h0 : col x = 0
    · simp [h0] at hside; omega
    · simp [h0] at hside; omega
  have h3 : 3 ∣ absDiff x y := hcol x hx y hy hceq
  rw [heq] at h3
  exact three_not_dvd_pow_two m h3

/-! ### Signed Integer Summation & Linear Detector Capacity Bound (Theorem B2) -/

theorem sumInt_foldl_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + sumInt l f := by
  induction l generalizing init with
  | nil => simp [sumInt]
  | cons a tl ih =>
    simp only [List.foldl_cons, sumInt]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons {α : Type} (a : α) (tl : List α) (f : α → Int) :
    sumInt (a :: tl) f = f a + sumInt tl f := by
  unfold sumInt
  simp only [List.foldl_cons, Int.zero_add]
  exact sumInt_foldl_shift tl f (f a)

theorem sumInt_partition {α : Type} (B : List Nat) (hnd : B.Nodup)
    (L : List α) (bucket : α → Nat) (f : α → Int)
    (hcover : ∀ x ∈ L, bucket x ∈ B) :
    sumInt L f = sumInt B (fun r => sumInt (L.filter (fun x => bucket x == r)) f) := by
  induction L with
  | nil =>
    have hz : ∀ B' : List Nat, sumInt B' (fun _ => 0) = 0 := by
      intro B'; induction B' with
      | nil => rfl
      | cons _ tl ih' => rw [sumInt_cons, ih']; rfl
    simp only [sumInt_nil, List.filter_nil]
    exact (hz B).symm
  | cons a tl ih =>
    rw [sumInt_cons, ih (fun x hx => hcover x (List.mem_cons_of_mem a hx))]
    have haB : bucket a ∈ B := hcover a (List.mem_cons_self ..)
    clear ih hcover
    induction B with
    | nil => cases haB
    | cons r rs ihB =>
      rw [List.nodup_cons] at hnd
      rw [sumInt_cons, sumInt_cons]
      by_cases har : bucket a = r
      · subst har
        have hfilt : (a :: tl).filter (fun x => bucket x == bucket a) =
            a :: tl.filter (fun x => bucket x == bucket a) := by simp
        rw [hfilt, sumInt_cons]
        have hrest : ∀ (rs' : List Nat), ¬ bucket a ∈ rs' →
            sumInt rs' (fun r' => sumInt ((a :: tl).filter (fun x => bucket x == r')) f) =
            sumInt rs' (fun r' => sumInt (tl.filter (fun x => bucket x == r')) f) := by
          intro rs'
          induction rs' with
          | nil => intro _; rfl
          | cons r' ts ihr =>
            intro hnot
            rw [sumInt_cons, sumInt_cons]
            have hne : bucket a ≠ r' := fun heq => hnot (heq ▸ List.mem_cons_self ..)
            have hbeq : (bucket a == r') = false := beq_false_of_ne hne
            have hf' : (a :: tl).filter (fun x => bucket x == r') = tl.filter (fun x => bucket x == r') := by
              simp [hbeq]
            rw [hf', ihr (fun hm => hnot (List.mem_cons_of_mem r' hm))]
        rw [hrest rs hnd.1]
        omega
      · have hbeq : (bucket a == r) = false := beq_false_of_ne har
        have hf' : (a :: tl).filter (fun x => bucket x == r) = tl.filter (fun x => bucket x == r) := by
          simp [hbeq]
        rw [hf']
        have haRs : bucket a ∈ rs := by
          cases haB with
          | head => exact absurd rfl har
          | tail _ h => exact h
        rw [← ihB hnd.2 haRs]
        omega

theorem sumInt_le_const {α : Type} (L : List α) (f : α → Int) (M : Int)
    (h : ∀ x ∈ L, f x ≤ M) : sumInt L f ≤ (L.length : Int) * M := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hcast1 : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
    have hcast : ((tl.length + 1 : Nat) : Int) * M = (tl.length : Int) * M + M := by
      rw [hcast1, Int.add_mul, Int.one_mul]
    rw [hcast]
    omega

/-- **Theorem B2 (Signed Linear Detector Capacity Bound for Any `m`-Colorable Graph)**:
    If `col : α → Nat` maps `V` into `{0, ..., m - 1}`, and for every color class `r < m`
    the positive-weight subset `V_r^+ := {x ∈ V : c x > 0 ∧ col x = r}` (which is an independent
    set whenever color classes are independent!) obeys `∑_{x ∈ V_r^+} c x ≤ τ`, then
    `∑_{x ∈ V, c x > 0} c x ≤ m * τ`.
    Specializes to `∑_{c_i > 0} c_i ≤ 2 * τ` for every bipartite graph (`m = 2`, e.g., `D = {2^k}`)! -/
theorem linear_detector_capacity_bound {α : Type} (V : List α) (m : Nat)
    (col : α → Nat) (c : α → Int) (τ : Int)
    (hcol : ∀ x ∈ V, col x < m)
    (hind : ∀ r < m, sumInt ((V.filter (fun x => decide (0 < c x))).filter (fun x => col x == r)) c ≤ τ) :
    sumInt (V.filter (fun x => decide (0 < c x))) c ≤ (m : Int) * τ := by
  let Vpos := V.filter (fun x => decide (0 < c x))
  have hcover : ∀ x ∈ Vpos, col x ∈ List.range m := fun x hx =>
    List.mem_range.mpr (hcol x (List.mem_filter.mp hx).1)
  rw [sumInt_partition (List.range m) List.nodup_range Vpos col c hcover]
  have hle := sumInt_le_const (List.range m)
    (fun r => sumInt (Vpos.filter (fun x => col x == r)) c) τ
    (fun r hr => hind r (List.mem_range.mp hr))
  rw [List.length_range] at hle
  exact hle

/-! ### 4. Theorem 1.2(a): Combinatorial Smooth-Tuple Sharpness (Necessity via Pigeonhole) -/

theorem strictlySorted_nodup {H : List Nat} (hs : StrictlySorted H) : H.Nodup := by
  induction H with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rcases hs with ⟨hab, hs'⟩
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hs'⟩
      have hge := strictlySorted_head_le hs' a hmem
      omega

theorem filter_ne_length_lt {B : List Nat} {a : Nat} (ha : a ∈ B) :
    (B.filter (fun x => x != a)).length < B.length := by
  induction B with
  | nil => cases ha
  | cons b bs ih =>
    cases ha with
    | head =>
      have hf : (a :: bs).filter (fun x => x != a) = bs.filter (fun x => x != a) := by simp
      rw [hf, List.length_cons]
      have hle := List.length_filter_le (p := fun x => x != a) (l := bs)
      omega
    | tail _ ha' =>
      have hlt := ih ha'
      by_cases hba : b = a
      · subst hba
        have hf : (b :: bs).filter (fun x => x != b) = bs.filter (fun x => x != b) := by simp
        rw [hf, List.length_cons]; omega
      · have hne : (b != a) = true := bne_iff_ne.mpr hba
        have hf : (b :: bs).filter (fun x => x != a) = b :: bs.filter (fun x => x != a) := by simp [hne]
        rw [hf, List.length_cons, List.length_cons]; omega

theorem exists_pigeonhole_collision {H B : List Nat} (f : Nat → Nat)
    (hnd : H.Nodup) (hmap : ∀ x ∈ H, f x ∈ B) (hlt : B.length < H.length) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ f x = f y := by
  induction H generalizing B with
  | nil => simp at hlt
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hhit : ∃ y ∈ tl, f y = f a
    · rcases hhit with ⟨y, hy, heq⟩
      have hne : a ≠ y := fun h => hnd.1 (h ▸ hy)
      exact ⟨a, List.mem_cons_self .., y, List.mem_cons_of_mem a hy, hne, heq.symm⟩
    · let B' := B.filter (fun r => r != f a)
      have hB'lt : B'.length < B.length := filter_ne_length_lt (hmap a (List.mem_cons_self ..))
      have hmap' : ∀ x ∈ tl, f x ∈ B' := by
        intro x hx
        rw [List.mem_filter]
        refine ⟨hmap x (List.mem_cons_of_mem a hx), bne_iff_ne.mpr ?_⟩
        intro heq; exact hhit ⟨x, hx, heq⟩
      have hlt' : B'.length < tl.length := by simp only [List.length_cons] at hlt; omega
      rcases ih hnd.2 hmap' hlt' with ⟨x, hx, y, hy, hne, heq⟩
      exact ⟨x, List.mem_cons_of_mem a hx, y, List.mem_cons_of_mem a hy, hne, heq⟩

/-- **Theorem 1.2(a) (Combinatorial Smooth-Tuple Sharpness — Necessity)**:
    If `H` is a strictly sorted admissible `k0`-tuple whose pairwise differences have all
    prime divisors in `S`, then EVERY prime `p ≤ k0` MUST belong to `S`.
    Combined with `primorialAP_admissible_and_smooth`, this proves exact combinatorial
    sharpness: an `S`-smooth admissible `k0`-tuple exists iff `S ⊇ {p ≤ k0}`! -/
theorem smooth_admissible_tuple_requires_all_primes_le_len
    (H : List Nat) (S : Nat → Prop)
    (hs : StrictlySorted H)
    (hadm : IsAdmissible H)
    (hsmooth : ∀ x ∈ H, ∀ y ∈ H, x < y → ∀ p : Nat, IsPrime p → p ∣ (y - x) → S p)
    (p : Nat) (hp : IsPrime p) (hle : p ≤ H.length) :
    S p := by
  rcases hadm p hp with ⟨r_miss, hr_miss_lt, hmiss⟩
  let B := (List.range p).filter (fun r => r != r_miss)
  have hBlt : B.length < p := by
    have h1 := filter_ne_length_lt (List.mem_range.mpr hr_miss_lt)
    rw [List.length_range] at h1
    exact h1
  have hmap : ∀ x ∈ H, x % p ∈ B := by
    intro x hx
    rw [List.mem_filter, List.mem_range]
    exact ⟨Nat.mod_lt x (by have := hp.1; omega), bne_iff_ne.mpr (hmiss x hx)⟩
  rcases exists_pigeonhole_collision (fun x => x % p) (strictlySorted_nodup hs) hmap (by omega) with
    ⟨x, hx, y, hy, hne, hmod⟩
  by_cases hxy : x < y
  · exact hsmooth x hx y hy hxy p hp (dvd_sub_of_mod_eq (by omega) hmod)
  · have hyx : y < x := by omega
    exact hsmooth y hy x hx hyx p hp (dvd_sub_of_mod_eq (by omega) hmod.symm)

/-!
### Admissible `S`-Smooth Difference-Graph Realization Core (Proposition 4.4)

Mechanizes the arithmetic primorial-scaling, all-prime admissibility, and prime-divisor
separation step proving that any CRT-separated realization `a : Fin k → Nat` of a finite
simple graph `Γ = (Fin k, E)` scales by `k#` to a strictly increasing admissible `k`-tuple
`H` whose `S`-smooth difference graph `G_S[H]` is isomorphic to `Γ`.
-/

/-- Absolute difference `|x - y|` on `Nat`. -/
def natAbsDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

private theorem natAbsDiff_mul_left (m x y : Nat) :
    natAbsDiff (m * x) (m * y) = m * natAbsDiff x y := by
  unfold natAbsDiff
  by_cases h : x ≤ y
  · have hm : m * x ≤ m * y := Nat.mul_le_mul_left m h
    simp only [h, hm, ↓reduceIte, Nat.mul_sub]
  · have hlt : y < x := by omega
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm : ¬ (m * x ≤ m * y) := by
        intro hle
        have := Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hm0)
        omega
      simp only [h, hm, ↓reduceIte, Nat.mul_sub]

private theorem strictlySorted_of_mono_map (k : Nat) (f : Nat → Nat)
    (hmono : ∀ i j, i < j → j < k → f i < f j) :
    StrictlySorted ((List.range k).map f) := by
  have haux : ∀ (L : List Nat),
      (∀ x ∈ L, x < k) → StrictlySorted L → StrictlySorted (L.map f) := by
    intro L hlt hss
    induction L with
    | nil => trivial
    | cons a tl ih =>
      cases tl with
      | nil => trivial
      | cons b r =>
        simp only [List.map_cons, StrictlySorted] at hss ⊢
        refine ⟨hmono a b hss.1 (hlt b (List.mem_cons_of_mem a (List.mem_cons_self ..))),
          ih (fun x hx => hlt x (List.mem_cons_of_mem a hx)) hss.2⟩
  have hrange : ∀ n : Nat, StrictlySorted (List.range n) := by
    intro n
    have hgen : ∀ (len start : Nat), StrictlySorted (List.range' start len) := by
      intro len
      induction len with
      | zero => intro _; trivial
      | succ l ih =>
        intro s
        cases l with
        | zero => trivial
        | succ l' =>
          simp only [List.range', StrictlySorted]
          exact ⟨by omega, ih (s + 1)⟩
    have heq : List.range n = List.range' 0 n := by
      simpa using (List.range_eq_range' (n := n))
    rw [heq]
    exact hgen n 0
  exact haux (List.range k) (fun x hx => List.mem_range.mp hx) (hrange k)

/-- **Admissible `S`-Smooth Difference-Graph Realization Core (Proposition 4.4).**
    Given any finite simple graph `E : Nat → Nat → Prop` on `{0, ..., k - 1}`, strictly
    increasing CRT representatives `a : Nat → Nat`, and non-edge witness primes `pNon i j > k`
    dividing `|a_i - a_j|` for each non-edge `(i, j)` while dividing no edge difference
    `|a_u - a_v|`, the primorial-scaled `k`-tuple `H := [k# * a_0, ..., k# * a_{k-1}]` is
    strictly sorted and admissible at EVERY prime, and for
    `S p := IsPrime p ∧ (p ≤ k ∨ ∃ u < k, ∃ v < k, E u v ∧ p ∣ |h_u - h_v|)`,
    every distinct pair `i, j < k` satisfies `E i j ↔ (all prime divisors of |h_i - h_j| lie in S)`. -/
theorem admissible_graph_realization_core
    (k : Nat) (E : Nat → Nat → Prop) (a : Nat → Nat) (pNon : Nat → Nat → Nat)
    (ha_mono : ∀ i j, i < j → j < k → a i < a j)
    (hp_prime : ∀ i j, i < k → j < k → i ≠ j → ¬ E i j → IsPrime (pNon i j))
    (hp_gt : ∀ i j, i < k → j < k → i ≠ j → ¬ E i j → k < pNon i j)
    (hp_dvd_non : ∀ i j, i < k → j < k → i ≠ j → ¬ E i j →
      pNon i j ∣ natAbsDiff (a i) (a j))
    (hp_ndvd_edge : ∀ i j, i < k → j < k → i ≠ j → ¬ E i j →
      ∀ u v, u < k → v < k → E u v → ¬ (pNon i j ∣ natAbsDiff (a u) (a v))) :
    let h : Nat → Nat := fun i => primorial k * a i
    let H : List Nat := (List.range k).map h
    let S : Nat → Prop := fun p =>
      IsPrime p ∧ (p ≤ k ∨ ∃ u, u < k ∧ ∃ v, v < k ∧ E u v ∧ p ∣ natAbsDiff (h u) (h v))
    H.length = k ∧
    StrictlySorted H ∧
    IsAdmissible H ∧
    (∀ i j, i < k → j < k → i ≠ j →
      (E i j ↔ ∀ p, IsPrime p → p ∣ natAbsDiff (h i) (h j) → S p)) := by
  intro h H S
  have hlen : H.length = k := by simp [H]
  have hpos : 0 < primorial k := primorial_pos k
  have hss : StrictlySorted H := by
    apply strictlySorted_of_mono_map k h
    intro i j hij hjk
    exact Nat.mul_lt_mul_of_pos_left (ha_mono i j hij hjk) hpos
  have hadm : IsAdmissible H := by
    intro p hp
    by_cases hpk : p ≤ k
    · refine ⟨1, by have := hp.1; omega, ?_⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      have hdvd : p ∣ primorial k * a i :=
        Nat.dvd_trans (prime_dvd_primorial hp hpk) (Nat.dvd_mul_right (primorial k) (a i))
      have hmod0 : (primorial k * a i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      dsimp only [h]; omega
    · exact admissibleAt_of_length_lt H p (by rw [hlen]; omega)
  refine ⟨hlen, hss, hadm, ?_⟩
  intro i j hi hj hne
  constructor
  · intro hE p hp hdvd
    exact ⟨hp, Or.inr ⟨i, hi, j, hj, hE, hdvd⟩⟩
  · intro hall
    apply Classical.byContradiction
    intro hnE
    have hpp : IsPrime (pNon i j) := hp_prime i j hi hj hne hnE
    have hpgt : k < pNon i j := hp_gt i j hi hj hne hnE
    have hdvd_h : pNon i j ∣ natAbsDiff (h i) (h j) := by
      dsimp only [h]
      rw [natAbsDiff_mul_left]
      exact Nat.dvd_trans (hp_dvd_non i j hi hj hne hnE)
        (Nat.dvd_mul_left (natAbsDiff (a i) (a j)) (primorial k))
    have hSp : S (pNon i j) := hall (pNon i j) hpp hdvd_h
    rcases hSp.2 with hle | ⟨u, hu, v, hv, hEuv, hdvd_uv⟩
    · omega
    · dsimp only [h] at hdvd_uv
      rw [natAbsDiff_mul_left] at hdvd_uv
      have hndvd_prim : ¬ (pNon i j ∣ primorial k) := by
        intro hdp
        have := (primorial_smooth k).2 (pNon i j) hpp hdp
        omega
      have hcop : Nat.Coprime (pNon i j) (primorial k) := by
        unfold Nat.Coprime
        rcases hpp.2 (Nat.gcd (pNon i j) (primorial k)) (Nat.gcd_dvd_left _ _) with h1 | hpeq
        · exact h1
        · exfalso; exact hndvd_prim (hpeq ▸ Nat.gcd_dvd_right _ _)
      have hdvd_a : pNon i j ∣ natAbsDiff (a u) (a v) := hcop.dvd_of_dvd_mul_left hdvd_uv
      exact hp_ndvd_edge i j hi hj hne hnE u v hu hv hEuv hdvd_a

end WcntSmoothGaps
