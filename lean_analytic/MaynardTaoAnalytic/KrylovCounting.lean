module

public import MaynardTaoAnalytic.LowMomentNumbers
public import MaynardTaoAnalytic.KrylovMonomials

@[expose] public section
/-! Correctness of the compact integer evaluator, independently of the operator.
Use labelled coordinates for the mathematical recurrence. The evaluator
collects equal exponents and computes all 24 coefficients in one pass. -/
namespace MaynardTaoAnalytic.Krylov
open Finset
open scoped Classical

variable {n : ℕ}

def degree (a : ℕ) (v : Fin n → ℕ) := a + ∑ i, v i
def hist (v : Fin n → ℕ) := ∑ i, 64 ^ v i
def encode (a : ℕ) (v : Fin n → ℕ) := a + 64 * hist v

def count : ℕ → ℕ → (Fin n → ℕ) → ℕ
  | 0, _, _ => 1
  | d+1, a, v => ∑ i, ∑ y ∈ range (a+v i+1+1),
      count d (a+v i+1-y) (Function.update v i y)

lemma degree_update (a : ℕ) (v : Fin n → ℕ) (i : Fin n) {y : ℕ} (hy : y ≤ a+v i+1) :
    degree (a+v i+1-y) (Function.update v i y) = degree a v + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    unfold degree
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove v i]
    simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne i _)]
    omega

lemma hist_update (v : Fin n → ℕ) (i : Fin n) (y : ℕ) :
    hist (Function.update v i y) = hist v - 64^(v i) + 64^y := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    unfold hist
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove (fun j => 64^v j) i]
    simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne i _)]
    omega

private def tail (v : Fin n → ℕ) (b : ℕ) :=
  ∑ i, if b ≤ v i then 64^(v i-b) else 0

private lemma tail_succ (v : Fin n → ℕ) (b : ℕ) :
    tail v b = (univ.filter (fun i => v i = b)).card + 64 * tail v (b+1) := by
  have he : (univ.filter (fun i => v i = b)).card =
      ∑ i, if v i = b then 1 else (0:ℕ) := by rw [← sum_filter]; simp
  rw [he, tail, tail, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (v i) b with h|h|h
  · simp [h.ne, h.not_ge, show ¬ b+1 ≤ v i by omega]
  · simp [h]
  · rw [ite_eq_left h.le, ite_eq_right (Ne.symm h.ne),
      ite_eq_left (show b+1 ≤ v i by omega), zero_add,
      show v i - b = v i - (b+1)+1 by omega, pow_succ']

lemma digit (v : Fin n → ℕ) (hn : n < 64) (b : ℕ) :
    hist v / 64^b % 64 = (univ.filter (fun i => v i = b)).card := by
  have hc (k : ℕ) : (univ.filter (fun i => v i = k)).card < 64 := by
    exact lt_of_le_of_lt (card_filter_le _ _) (by simpa using hn)
  have hd (k : ℕ) : hist v / 64^k = tail v k := by
    induction k with
    | zero => simp [hist, tail]
    | succ k ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, tail_succ, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (hc k), zero_add]
  rw [hd, tail_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc b)]

private lemma ns_eq (f : ℕ → ℕ) (n : ℕ) : ns f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ns]
  | succ n ih => rw [ns, sum_range_succ, ih]

private lemma force_eq (f : ℕ → ℕ) (x : ℕ) : normArg f x = f x := by
  cases x <;> rfl

private lemma scan_zero (f : ℕ → ℕ) (a j l b : ℕ) (hz : j/64^b = 0) :
    scan f a j l b = 0 := by
  cases l with
  | zero => rfl
  | succ l => simp only [scan, hz, ↓reduceIte]

private lemma scan_sum (f : ℕ → ℕ) (a j l b : ℕ) :
    scan f a j l b = ∑ i ∈ range l,
      (j / 64^(b+i) % 64) * addAll f (64*(j-64^(b+i))) (a+(b+i)+1) := by
  induction l generalizing b with
  | zero => simp [scan]
  | succ l ih =>
    rw [sum_range_succ', scan]
    have he (i : ℕ) : b+(i+1) = b+1+i := by omega
    have hrest : (∑ i ∈ range l,
        (j / 64^(b+(i+1)) % 64) * addAll f (64*(j-64^(b+(i+1)))) (a+(b+(i+1))+1)) =
        scan f a j l (b+1) := by
      rw [ih]
      exact sum_congr rfl fun i _ => by rw [he i]
    rw [hrest, Nat.add_zero, force_eq, force_eq]
    by_cases hz : j/64^b = 0
    · have h' : j/64^(b+1) = 0 := by rw [pow_succ, ← Nat.div_div_eq_div_mul, hz]
      simp [hz, scan_zero f a j l (b+1) h']
    · by_cases h : j/64^b % 64 = 0 <;> simp [hz, h]

lemma scan_correct (f : ℕ → ℕ) (a : ℕ) (v : Fin n → ℕ) (hn : n < 64)
    (hv : ∀ i, v i < 24) :
    scan f a (hist v) 24 0 =
      ∑ i, ∑ y ∈ range (a+v i+1+1), f (encode (a+v i+1-y) (Function.update v i y)) := by
  let G (b : ℕ) := addAll f (64*(hist v-64^b)) (a+b+1)
  have hg (i : Fin n) :
      (∑ y ∈ range (a+v i+1+1), f (encode (a+v i+1-y) (Function.update v i y))) = G (v i) := by
    unfold G addAll
    rw [ns_eq]
    refine sum_congr rfl fun y _ => ?_
    rw [force_eq, encode, hist_update, pow_succ']
    congr 1; ring
  simp_rw [hg]
  rw [scan_sum]
  simp only [Nat.zero_add, digit v hn]
  have h := Finset.sum_fiberwise_of_maps_to (s := univ) (t := range 24)
    (g := v) (f := fun i => G (v i)) (fun i _ => mem_range.mpr (hv i))
  rw [← h]
  refine sum_congr rfl fun b _ => ?_
  have hh := sum_congr (s₁ := univ.filter (fun i => v i = b)) rfl
    (fun i hi => congrArg G (show v i = b from (mem_filter.mp hi).2))
  rw [hh, sum_const, smul_eq_mul]

lemma count_one (a : ℕ) (v : Fin n → ℕ) :
    count 1 a v = n*(a+2) + ∑ i, v i := by
  rw [count]
  simp only [count, sum_const, card_range, smul_eq_mul, mul_one]
  simp_rw [show ∀ i, a+v i+1+1 = a+2+v i by intro i; omega]
  simp [sum_add_distrib]

lemma count_bound (hn : n ≤ 46) (d a : ℕ) (v : Fin n → ℕ) (h : degree a v + d ≤ 23) :
    count d a v ≤ 1200^d := by
  induction d generalizing a v with
  | zero => simp [count]
  | succ d ih =>
    rw [count]
    calc
      _ ≤ ∑ _i : Fin n, 25*1200^d := by
        refine sum_le_sum fun i _ => ?_
        have hvi : a+v i ≤ degree a v := Nat.add_le_add_left
          (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) _
        calc
          _ ≤ ∑ _y ∈ range (a+v i+1+1), 1200^d := by
            refine sum_le_sum fun y hy => ih _ _ ?_
            rw [degree_update _ _ _ (Nat.le_of_lt_succ (mem_range.mp hy))]
            omega
          _ = (a+v i+1+1)*1200^d := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      _ = (n*25)*1200^d := by simp [mul_assoc]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)


def packed (D a : ℕ) (v : Fin n → ℕ) :=
  ∑ j ∈ range D, B^j * count j a v

lemma packed_succ (D a : ℕ) (v : Fin n → ℕ) :
    packed (D+1) a v = 1 + B * ∑ i, ∑ y ∈ range (a+v i+1+1),
      packed D (a+v i+1-y) (Function.update v i y) := by
  unfold packed
  rw [sum_range_succ', pow_zero, one_mul, count, add_comm]
  simp_rw [pow_succ', count, mul_assoc]
  rw [← Finset.mul_sum]
  congr 2
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma ways_packed (hn : n ≤ 46) (d a : ℕ) (v : Fin n → ℕ) (h : degree a v + d = 22) :
    ways n d (encode a v) = packed (d+2) a v := by
  have ha : a < 64 := by unfold degree at h; omega
  have hx : encode a v % 64 = a := by
    rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hj : encode a v / 64 = hist v := by
    rw [encode, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, zero_add]
  induction d generalizing a v with
  | zero =>
    unfold degree at h
    have he : 22-a = ∑ i, v i := by omega
    rw [ways, hx, he]
    change _ = packed 2 a v
    unfold packed
    rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul,
      count, pow_one, count_one]
  | succ d ih =>
    have hv (i : Fin n) : v i < 24 := by
      have hvi : v i ≤ ∑ j, v j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      unfold degree at h; omega
    rw [ways, hx, hj, scan_correct _ _ _ (by omega) hv,
      show d+1+2 = d+2+1 by omega, packed_succ]
    congr 2
    refine sum_congr rfl fun i _ => sum_congr rfl fun y hy => ?_
    apply ih
    · rw [degree_update _ _ _ (Nat.le_of_lt_succ (mem_range.mp hy))]; omega
    · unfold degree at h
      have hvi : v i ≤ ∑ j, v j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    · unfold encode; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
        have hvi : v i ≤ ∑ j, v j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        unfold degree at h; omega)]
    · unfold encode; rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by
        have hvi : v i ≤ ∑ j, v j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        unfold degree at h; omega), zero_add]

private lemma extract {f : ℕ → ℕ} {D : ℕ} (hf : ∀ j < D, f j < B) {i : ℕ} (hi : i < D) :
    (∑ j ∈ range D, B^j*f j) / B^i % B = f i := by
  induction D generalizing i f with
  | zero => omega
  | succ D ih =>
    have h0 := hf 0 (by omega)
    rw [sum_range_succ', pow_zero, one_mul, add_comm]
    simp_rw [pow_succ', mul_assoc, ← Finset.mul_sum]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (show 0 < B by unfold B; positivity),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

def momentNum (n d : ℕ) := allWitnesses n / B^d % B

abbrev CertifiedDim (n : ℕ) : Prop :=
  n ∈ ({20,32,36,46} : Finset ℕ) ∨ 3 ≤ n ∧ n ≤ 10

theorem count_exact {n d : ℕ} (hn : CertifiedDim n) (hd : d ≤ 23) :
    count d 0 (fun _ : Fin n => 0) = momentNum n d := by
  have he : momentTable n = allWitnesses n := by
    rcases hn with hn|⟨h,h'⟩
    · simp only [mem_insert, mem_singleton] at hn
      rcases hn with rfl|rfl|rfl|rfl
      · exact moment_table_twenty
      · exact moment_table_thirtytwo
      · exact moment_table_thirtysix
      · exact moment_table_fortysix
    · exact small_moment_tables h h'
  have h46 : n ≤ 46 := by simp only [CertifiedDim, mem_insert, mem_singleton] at hn; omega
  have henc : 64*n = encode 0 (fun _ : Fin n => 0) := by simp [encode, hist]
  rw [momentNum, ← he, momentTable, henc, ways_packed h46 _ _ _ (by simp [degree])]
  symm
  refine extract (f := fun j => count j 0 (fun _ : Fin n => 0)) ?_ (by omega : d < 22+2)
  intro j hj
  exact (count_bound h46 _ _ _ (by simp [degree]; omega)).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 1200) (show j ≤ 23 by omega)).trans_lt
      (by decide +kernel : 1200^23 < B))

end MaynardTaoAnalytic.Krylov
