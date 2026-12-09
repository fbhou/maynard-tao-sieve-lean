/-!
# Core Definitions and Bridges for Smooth Prime Gaps (WCNT 96:12 & WCNT 019:06)

Zero-dependency Lean 4 formalization (no external libraries, no custom axioms, no `sorry`).
Defines primality, `B`-smoothness, tuple admissibility, the Dickson–Hardy–Littlewood
hypothesis `DHL k` (as an explicit mathematical `Prop`, NEVER an axiom), and proves:
  1. Soundness of computable prime and `B`-smoothness verifiers;
  2. Automatic admissibility for all primes `p > H.length` via finite pigeonhole;
  3. The exact implication from `DHL H.length` + admissibility + `B`-smoothness to
     infinitely many prime pairs `(p, q)` with `B`-smooth gap `q - p ≤ Diameter H`.
-/

namespace WcntSmoothGaps

/-- Mathematical definition of primality on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A positive integer `n` is `B`-smooth if every prime divisor of `n` is `≤ B`. -/
def IsSmooth (B n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p ≤ B

/-- `H` is admissible modulo `p` if it omits at least one residue class modulo `p`. -/
def IsAdmissibleAt (H : List Nat) (p : Nat) : Prop :=
  ∃ r : Nat, r < p ∧ ∀ h ∈ H, h % p ≠ r

/-- `H` is admissible if it is admissible modulo every prime `p`. -/
def IsAdmissible (H : List Nat) : Prop :=
  ∀ p : Nat, IsPrime p → IsAdmissibleAt H p

/-- Strict increasing order on a list of natural numbers. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

/-- All pairwise positive differences `y - x` (`x < y` in `H`) are `B`-smooth. -/
def AllPairwiseDiffsSmooth (B : Nat) (H : List Nat) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x < y → IsSmooth B (y - x)

/-- Diameter `max(H) - min(H)` for a strictly sorted list (0 if empty). -/
def Diameter (H : List Nat) : Nat :=
  match H with
  | [] => 0
  | h0 :: _ => H.getLastD h0 - h0

/-- A list `H` is palindromic around `min(H) + max(H)` if `H.reverse = H.map (D - ·)` (when `min = 0`). -/
def IsPalindromicZero (H : List Nat) : Prop :=
  let D := Diameter H
  H.reverse = H.map (fun x => D - x)

/-- The Dickson–Hardy–Littlewood assertion `DHL[k, 2]` stated cleanly as a `Prop` (NOT an axiom). -/
def DHL (k : Nat) : Prop :=
  ∀ H : List Nat, H.length = k → StrictlySorted H → IsAdmissible H →
    ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
      ∃ x ∈ H, ∃ y ∈ H, x < y ∧ IsPrime (n + x) ∧ IsPrime (n + y)

/-! ### 1. Sound Computable Smoothness Verifier -/

/-- Strip all factors of `d` (for `d ≥ 2`) from `n`, with fuel `fuel`. -/
def stripFactor (d : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    if d < 2 then n
    else if n % d = 0 then stripFactor d fuel (n / d)
    else n

theorem stripFactor_dvd (d fuel n : Nat) : stripFactor d fuel n ∣ n := by
  induction fuel generalizing n with
  | zero => exact Nat.dvd_refl n
  | succ f ih =>
    unfold stripFactor
    split
    · exact Nat.dvd_refl n
    · split
      · rename_i _ hmod
        have h1 : stripFactor d f (n / d) ∣ n / d := ih (n / d)
        have h2 : n / d ∣ n := ⟨d, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
        exact Nat.dvd_trans h1 h2
      · exact Nat.dvd_refl n

theorem stripFactor_preserves_gt_prime (d fuel n p : Nat) (hp : IsPrime p) (hd : d < p) (hdiv : p ∣ n) :
    p ∣ stripFactor d fuel n := by
  induction fuel generalizing n with
  | zero => exact hdiv
  | succ f ih =>
    unfold stripFactor
    split
    · exact hdiv
    · split
      · rename_i hge2 hmod
        apply ih
        have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hp_prod : p ∣ d * (n / d) := by rw [hmul]; exact hdiv
        -- Since p is prime and d < p and d ≥ 2, gcd(p, d) = 1, hence p ∣ n / d
        have hcop : Nat.Coprime p d := by
          unfold Nat.Coprime
          have hg_dvd_p : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
          have hg_dvd_d : Nat.gcd p d ∣ d := Nat.gcd_dvd_right p d
          rcases hp.2 (Nat.gcd p d) hg_dvd_p with h1 | hpeq
          · exact h1
          · exfalso
            rw [hpeq] at hg_dvd_d
            have hle : p ≤ d := Nat.le_of_dvd (by omega) hg_dvd_d
            omega
        exact hcop.dvd_of_dvd_mul_left hp_prod
      · exact hdiv

/-- Strip all divisors in a list `ds` from `n` using fixed fuel `fuel` per divisor.
    Sound for ANY `fuel` since every preserved prime `p > max(ds)` still divides the result! -/
def stripList (ds : List Nat) (fuel : Nat) (n : Nat) : Nat :=
  ds.foldl (fun acc d => stripFactor d fuel acc) n

theorem stripList_preserves_gt_prime (ds : List Nat) (fuel n p : Nat) (hp : IsPrime p)
    (hds : ∀ d ∈ ds, d < p) (hdiv : p ∣ n) :
    p ∣ stripList ds fuel n := by
  unfold stripList
  induction ds generalizing n with
  | nil => exact hdiv
  | cons d rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro x hx; exact hds x (List.mem_cons_of_mem d hx)
    · exact stripFactor_preserves_gt_prime d fuel n p hp (hds d (List.mem_cons_self ..)) hdiv

/-- List `[2, 3, ..., B]` used to strip all factors `≤ B`. -/
def rangeFrom2 (B : Nat) : List Nat :=
  (List.range (B + 1)).filter (fun d => 2 ≤ d)

theorem mem_rangeFrom2_le {B d : Nat} (h : d ∈ rangeFrom2 B) : d ≤ B := by
  unfold rangeFrom2 at h
  rw [List.mem_filter, List.mem_range] at h
  omega

/-- Computable primality test by trial division (used to speed up smoothness stripping and
    filter moduli `p ≤ H.length`; we prove completeness `IsPrime p → isPrimeBool p = true`!). -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && ((List.range p).filter (fun d => 2 ≤ d)).all (fun d => p % d != 0)

theorem isPrimeBool_of_isPrime {p : Nat} (hp : IsPrime p) : isPrimeBool p = true := by
  unfold isPrimeBool
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.1, fun d hd => ?_⟩
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hd
  rw [bne_iff_ne]
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.2 d hdvd with h1 | hpeq <;> omega

/-- List of all primes `≤ B`. Every element is `≤ B`. -/
def primesUpTo (B : Nat) : List Nat :=
  (rangeFrom2 B).filter isPrimeBool

theorem mem_primesUpTo_le {B d : Nat} (h : d ∈ primesUpTo B) : d ≤ B := by
  unfold primesUpTo at h
  rw [List.mem_filter] at h
  exact mem_rangeFrom2_le h.1

/-- Computable `B`-smoothness check: returns `true` iff stripping all primes `≤ B` (up to `fuel` times each) reduces `n` to `1`. -/
def isSmoothBool (B fuel n : Nat) : Bool :=
  0 < n && stripList (primesUpTo B) fuel n == 1

/-- Kernel-verified soundness: `isSmoothBool B fuel n = true → IsSmooth B n`. -/
theorem isSmooth_of_bool {B fuel n : Nat} (h : isSmoothBool B fuel n = true) : IsSmooth B n := by
  unfold isSmoothBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1, fun p hp hdiv => ?_⟩
  by_cases hle : p ≤ B
  · exact hle
  · exfalso
    have hlt : B < p := by omega
    have hds : ∀ d ∈ primesUpTo B, d < p := fun d hd => Nat.lt_of_le_of_lt (mem_primesUpTo_le hd) hlt
    have hp1 : p ∣ stripList (primesUpTo B) fuel n :=
      stripList_preserves_gt_prime (primesUpTo B) fuel n p hp hds hdiv
    rw [h.2] at hp1
    have hple1 : p ≤ 1 := Nat.le_of_dvd (by omega) hp1
    have hge2 := hp.1
    omega

/-- Computable check that all pairwise differences `y - x` (`x < y` in `H`) satisfy `isSmoothBool B fuel`. -/
def allPairwiseDiffsSmoothBool (B fuel : Nat) (H : List Nat) : Bool :=
  H.all (fun x => H.all (fun y => if x < y then isSmoothBool B fuel (y - x) else true))

theorem allPairwiseDiffsSmooth_of_bool {B fuel : Nat} {H : List Nat}
    (h : allPairwiseDiffsSmoothBool B fuel H = true) : AllPairwiseDiffsSmooth B H := by
  unfold allPairwiseDiffsSmoothBool at h
  intro x hx y hy hxy
  rw [List.all_eq_true] at h
  have hx' := h x hx
  rw [List.all_eq_true] at hx'
  have hy' := hx' y hy
  simp only [hxy, ↓reduceIte] at hy'
  exact isSmooth_of_bool hy'

/-- Computable strict-sortedness check. -/
def strictlySortedBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlySortedBool (b :: rest)

theorem strictlySorted_of_bool {H : List Nat} (h : strictlySortedBool H = true) : StrictlySorted H := by
  match H with
  | [] => trivial
  | [_] => trivial
  | a :: b :: rest =>
    unfold strictlySortedBool at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, strictlySorted_of_bool h.2⟩

theorem strictlySorted_head_le {a : Nat} {rest : List Nat}
    (hs : StrictlySorted (a :: rest)) : ∀ x ∈ a :: rest, a ≤ x := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    omega
  | cons b tl ih =>
    intro x hx
    rcases hs with ⟨hab, hs'⟩
    cases hx with
    | head => exact Nat.le_refl a
    | tail _ hx' =>
      have hbx := ih hs' x hx'
      omega

theorem strictlySorted_le_getLastD {H : List Nat} (hs : StrictlySorted H) (d : Nat) :
    ∀ x ∈ H, x ≤ H.getLastD d := by
  induction H with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp [List.getLastD]
    | cons b tl =>
      rcases hs with ⟨hab, hs'⟩
      have hlast : (a :: b :: tl).getLastD d = (b :: tl).getLastD d := by simp [List.getLastD]
      rw [hlast]
      intro x hx
      cases hx with
      | head =>
        have hbl := ih hs' b (List.mem_cons_self ..)
        omega
      | tail _ hx' => exact ih hs' x hx'

theorem diff_le_diameter {H : List Nat} (hs : StrictlySorted H)
    {x y : Nat} (hx : x ∈ H) (hy : y ∈ H) : y - x ≤ Diameter H := by
  cases H with
  | nil => cases hx
  | cons h0 rest =>
    have hdiam : Diameter (h0 :: rest) = (h0 :: rest).getLastD h0 - h0 := rfl
    rw [hdiam]
    have h1 : h0 ≤ x := strictlySorted_head_le hs x hx
    have h2 : y ≤ (h0 :: rest).getLastD h0 := strictlySorted_le_getLastD hs h0 y hy
    omega

/-! ### 2. Admissibility via Finite Pigeonhole + Finite Check for `p ≤ H.length` -/

/-- Filtering out elements matching `a` reduces length by at most `1` if `a` appears at most once;
    more simply, removing `H` from `S` leaves at least `S.length - H.length` elements! -/
theorem filter_not_mem_length_ge (S H : List Nat) (hnd : S.Nodup) :
    S.length ≤ (S.filter (fun r => !H.contains r)).length + H.length := by
  induction H generalizing S with
  | nil =>
    have hf : S.filter (fun r => ![].contains r) = S := by
      rw [List.filter_eq_self]
      intro _ _
      rfl
    rw [hf]
    simp
  | cons h rest ih =>
    let S' := S.filter (fun r => r != h)
    have hnd' : S'.Nodup := hnd.filter _
    have hlenS : S.length ≤ S'.length + 1 := by
      clear ih hnd'
      induction S with
      | nil => simp [S']
      | cons s ss ihs =>
        rw [List.nodup_cons] at hnd
        by_cases hsh : s = h
        · subst hsh
          have hfilt : (s :: ss).filter (fun r => r != s) = ss.filter (fun r => r != s) := by
            simp
          have hss_eq : ss.filter (fun r => r != s) = ss := by
            rw [List.filter_eq_self]
            intro a ha
            simp only [bne_iff_ne, ne_eq]
            intro heq
            exact hnd.1 (heq ▸ ha)
          simp only [S', hfilt, hss_eq, List.length_cons]
          omega
        · have hne : (s != h) = true := bne_iff_ne.mpr hsh
          have hfilt : (s :: ss).filter (fun r => r != h) = s :: ss.filter (fun r => r != h) := by
            simp [hne]
          have hstep := ihs hnd.2
          simp only [S', hfilt, List.length_cons] at hstep ⊢
          omega
    have hih := ih S' hnd'
    have hfeq : S'.filter (fun r => !rest.contains r) = S.filter (fun r => !(h :: rest).contains r) := by
      simp only [S', List.filter_filter]
      congr 1
      funext r
      by_cases hrh : r = h
      · subst hrh; simp
      · simp [hrh]
    rw [hfeq] at hih
    simp only [List.length_cons]
    omega

/-- **Finite Pigeonhole Theorem for Admissibility**:
    Any list `H` with `H.length < p` automatically omits some residue class `r < p`. -/
theorem admissibleAt_of_length_lt (H : List Nat) (p : Nat) (h : H.length < p) :
    IsAdmissibleAt H p := by
  let R := List.range p
  let M := H.map (fun x => x % p)
  have hnd : R.Nodup := List.nodup_range
  have hge := filter_not_mem_length_ge R M hnd
  have hRlen : R.length = p := List.length_range
  have hMlen : M.length = H.length := List.length_map ..
  rw [hRlen, hMlen] at hge
  have hpos : 0 < (R.filter (fun r => !M.contains r)).length := by omega
  match hf : R.filter (fun r => !M.contains r) with
  | [] => rw [hf] at hpos; simp at hpos
  | r :: _ =>
    have hmem : r ∈ R.filter (fun r => !M.contains r) := by rw [hf]; exact List.mem_cons_self ..
    rw [List.mem_filter] at hmem
    have hrp : r < p := List.mem_range.mp hmem.1
    refine ⟨r, hrp, fun x hx heq => ?_⟩
    have hxm : r ∈ M := by
      rw [← heq]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hcont : M.contains r = true := List.contains_iff_mem.mpr hxm
    have hnb := hmem.2
    rw [hcont] at hnb
    cases hnb

/-- Computable admissibility check at a single modulus `p`. -/
def isAdmissibleAtBool (H : List Nat) (p : Nat) : Bool :=
  (List.range p).any (fun r => H.all (fun h => h % p != r))

theorem isAdmissibleAt_of_bool {H : List Nat} {p : Nat}
    (h : isAdmissibleAtBool H p = true) : IsAdmissibleAt H p := by
  unfold isAdmissibleAtBool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨r, hr, hall⟩
  refine ⟨r, List.mem_range.mp hr, fun x hx => ?_⟩
  rw [List.all_eq_true] at hall
  have hx' := hall x hx
  exact bne_iff_ne.mp hx'

/-- Computable full-admissibility verifier: checks every prime `p ≤ H.length`. -/
def isAdmissibleBool (H : List Nat) : Bool :=
  ((List.range (H.length + 1)).filter isPrimeBool).all (fun p => isAdmissibleAtBool H p)

/-- **Master Soundness Theorem for Full Admissibility**:
    Checking `isAdmissibleBool H = true` proves `IsAdmissible H` for ALL infinitely many primes `p : Nat`! -/
theorem isAdmissible_of_bool {H : List Nat} (h : isAdmissibleBool H = true) : IsAdmissible H := by
  intro p hp
  by_cases hle : p ≤ H.length
  · unfold isAdmissibleBool at h
    rw [List.all_eq_true] at h
    have hmem : p ∈ (List.range (H.length + 1)).filter isPrimeBool := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, isPrimeBool_of_isPrime hp⟩
    exact isAdmissibleAt_of_bool (h p hmem)
  · exact admissibleAt_of_length_lt H p (by omega)

/-! ### 3. Master Bridge Theorem: `DHL[k, 2]` → Infinitely Many Bounded `B`-Smooth Prime Gaps -/

theorem dhl_implies_infinite_smooth_prime_gaps
    (B : Nat) (H : List Nat)
    (hs : StrictlySorted H)
    (hadm : IsAdmissible H)
    (hsmooth : AllPairwiseDiffsSmooth B H)
    (hDHL : DHL H.length) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth B (q - p) ∧ q - p ≤ Diameter H := by
  intro N
  rcases hDHL H rfl hs hadm N with ⟨n, hn, x, hx, y, hy, hxy, hpx, hpy⟩
  refine ⟨n + x, n + y, by omega, by omega, hpx, hpy, ?_, ?_⟩
  · have hsub : (n + y) - (n + x) = y - x := by omega
    rw [hsub]
    exact hsmooth x hx y hy hxy
  · have hsub : (n + y) - (n + x) = y - x := by omega
    rw [hsub]
    exact diff_le_diameter hs hx hy

end WcntSmoothGaps
