module

public import MaynardTaoAnalytic.TailArithmetic

@[expose] public section

/-! Translate exact integer tests to the real inequalities required for
a whole interval of residual clique numbers. -/
namespace MaynardTaoAnalytic.Tail
open Real Fr Packing
open scoped Classical

/-- Endpoints, multiplier bound, binary logarithm scale, and fixed-point
witnesses in units of 10⁻⁸. -/
structure Row where
  l : ℕ
  u : ℕ
  m : ℕ
  j : ℕ
  frac : ℕ
  E : ℕ
  T : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  p : ℕ
  q : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  R : ℕ
  v : ℕ
  K : ℕ
  arg : ℕ
  rate : ℕ

namespace Row

def baseOK (w : Row) : Bool :=
  let n := N (max w.l 52 - 1)
  let x := dec w.frac
  let E := dec w.E
  let lo := N w.j * divN (N 693147) 1000000 + logPoly x
  (x.lt (N 1)) && (((N 1+x)*N (2^w.j)).le (n*(N 1-x))) &&
    ((N 3).le E) &&
    ((E*(N 4*n^3)).le ((n+N 1)*(N 4*n^2*(lo-divN (N 578) 1000)+N 4*n-N 1))) &&
    ((dec w.T*n*E+N 2*E).le ((n-N 1)*E^2+divN (N 1526) 1000*n))

def startOK (w : Row) : Bool :=
  decide (52 ≤ w.l ∨ w.T ≤ 359310000 ∨
    w.T*10 + lowH 46 + 46 ≤ 3764000000 + lowH (min (w.l-1) 46))

def expOK (w : Row) : Bool :=
  decide (8 ≤ w.m ∧ 0 < w.T ∧ w.x < 100000000 ∧ w.y ≤ w.x ∧ w.z ≤ w.y ∧ w.x^2 ≤ 100000000*w.z) &&
  negExpCheck w.T 1 1 w.x && negExpCheck w.T 13 12 w.y && negExpCheck w.T 29 21 w.z &&
  negExpCheck w.T 12 13 w.p && negExpCheck w.T 21 29 w.q && negExpCheck w.T 1 2 w.a &&
  (negExpCheck w.T 1 3 w.b || negExpCheck w.T 4 (w.m-4) w.b) &&
  (negExpCheck w.T 1 4 w.c || negExpCheck w.T 4 (w.m-4) w.c) &&
  negExpCheck w.T 4 (w.m-4) w.d

def feesOK (w : Row) : Bool :=
  let s := N w.u
  let x := dec w.x
  let v := dec w.v - dec w.R
  let W := divN (s+N 6) 6 * x
  let a := f2 s
  let b := f3 s
  let c := f4 s
  let b' := (b-N 1)*(x^2-x^3)
  let c' := (c-N 1)*(x^3-x^4)
  W.lt (N 1) && (f5 s*x^4).le (N w.l * dec w.R*(N 1-W)) &&
    (a*(x-x^2)+b*(x^2-x^3)+c*(x^3-x^4)).le v &&
    (dec w.p+(a-N 1)*(x-x^2)+b'+c').le v &&
    (dec w.q+(a-N 1)*(dec w.y-x^2)+b'+c').le v &&
    (dec w.a+(a-N 1)*(dec w.z-x^2)+b'+c').le v &&
    (dec w.b+b'+c').le v && (dec w.c+c').le v && (dec w.d).le v

def rateOK (w : Row) : Bool :=
  let W := N (max w.u 52)
  let v := dec w.v
  let K := dec w.K
  let z := dec w.arg
  (N 0).lt v && v.le (divN (N 4) 5) && (N w.m-N 4).le (N 3*N w.l*(N 1-v)) &&
    (N 1).le K &&
    ((N 1+divN (N 2*W) 3)*v).le K &&
    ((N 1+divN (N 2*W*N 2) 3)*v^2).le K &&
    ((N 1+divN (N 2*W*N 3) 3)*v^3).le K &&
    ((N 1+divN (N 2*W*N 4) 3)*v^4).le K &&
    z.lt (N 1) && ((N 1+z)*v).le (N 1-z) &&
    (dec w.rate).le (N w.l*(v-N 1+logPoly z)) && rateCheck w.K w.rate

def ok (w : Row) : Bool := w.baseOK && w.startOK && w.expOK && w.feesOK && w.rateOK

private lemma grid_nonneg (n : ℕ) : 0 ≤ grid n := by unfold grid; positivity

lemma base_sound (w : Row) (h : w.baseOK = true) :
    Nonempty (BaseTest (max w.l 52 - 1) (grid w.T)) := by
  simp only [baseOK, Bool.and_eq_true, le_iff, lt_iff, val_N, val_dec, val_mul, val_pow, val_add,
    val_sub, val_div, val_logPoly, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,he⟩,hl⟩,hb⟩ := h
  exact ⟨⟨w.j, grid w.frac, grid w.E, grid_nonneg _, hx, hy, he, by
    rw [show (0.693147:ℝ) = 693147/1000000 by norm_num,
      show (0.578:ℝ) = 578/1000 by norm_num]
    exact hl, by rw [show (1.526:ℝ) = 1526/1000 by norm_num]; exact hb⟩⟩

lemma start_sound (w : Row) (h : w.startOK = true) :
    52 ≤ w.l ∨ grid w.T ≤ 3.5931 ∨
    grid w.T*1000000000 + lowH 46 + 46 ≤ 3764000000 + (lowH (min (w.l-1) 46):ℝ) := by
  rw [startOK, decide_eq_true_eq] at h
  rcases h with h | h | h
  · exact Or.inl h
  · have h' : (w.T:ℝ) ≤ 359310000 := by exact_mod_cast h
    exact Or.inr (Or.inl (by unfold grid; linarith))
  · have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    exact Or.inr (Or.inr (by unfold grid; linarith))

lemma rate_sound (w : Row) (h : w.rateOK = true) :
    Nonempty (RateTest w.l (max w.u 52 : ℕ) w.m (grid w.v)) := by
  simp only [rateOK, Bool.and_eq_true, le_iff, lt_iff, val_N, val_dec, val_mul, val_pow, val_add,
    val_sub, val_div, val_logPoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hv'⟩,hs⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,hz⟩,harg⟩,hb⟩,hk⟩ := h
  have hl := logLower_le (grid_nonneg _) hz (y := (grid w.v)⁻¹)
    (by rw [inv_mul_eq_div, le_div_iff₀ hv]; exact harg)
  rw [log_inv] at hl
  refine ⟨⟨grid w.K, grid w.rate, hv, hv', hs, h0, h1, h2, h3, h4, grid_nonneg _,
    hb.trans ?_, Fr.rate_sound hk⟩⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith

set_option maxHeartbeats 600000 in
lemma sound (w : Row) (h : w.ok = true) : Nonempty (Window w.l w.u w.m) := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hbase,hstart⟩,he⟩,hf⟩,hr⟩ := h
  obtain ⟨base⟩ := w.base_sound hbase
  obtain ⟨test⟩ := w.rate_sound hr
  simp only [feesOK, Bool.and_eq_true, le_iff, lt_iff, val_N, val_dec, val_mul, val_pow, val_add,
    val_sub, val_div, val_f2, val_f3, val_f4, val_f5, Nat.cast_ofNat, Nat.cast_one] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hρ,hR⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := hf
  simp only [expOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,ht,hx,hy,hz,hsq⟩,ex⟩,ey⟩,ez⟩,ep⟩,eq⟩,ea⟩,eb⟩,ec⟩,ed⟩ := he
  have hcap {y : ℕ} (h : negExpCheck w.T 4 (w.m-4) y = true) :
      exp (-grid w.T*(4/((w.m:ℝ)-4))) ≤ grid y := by
    have ht := negExp_sound (by omega) h
    push_cast [Nat.cast_sub (by omega : 4 ≤ w.m)] at ht
    exact ht
  refine ⟨⟨grid w.T, grid w.R, grid w.v, base, w.start_sound hstart,
    ⟨grid w.x, grid w.y, grid w.z, grid w.p, grid w.q, grid w.a, grid w.b, grid w.c, grid w.d,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap ed, hρ, grid_nonneg _,
      h0,h1,h2,h3,h4,h5,h6⟩, hR, test⟩⟩
  · exact_mod_cast hm
  · unfold grid; positivity
  · simpa using negExp_sound (by decide) ex
  · unfold grid; rw [div_lt_one (by norm_num)]; exact_mod_cast hx
  · simpa using negExp_sound (by decide) ey
  · simpa using negExp_sound (by decide) ez
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hy : (w.y:ℝ) ≤ w.x) (by norm_num)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hz : (w.z:ℝ) ≤ w.y) (by norm_num)
  · have hh := (Nat.cast_le (α := ℝ)).mpr hsq
    push_cast at hh
    unfold grid; linarith
  · simpa using negExp_sound (by decide) ep
  · simpa using negExp_sound (by decide) eq
  · simpa using negExp_sound (by decide) ea
  · exact eb.imp (fun hh => by simpa using negExp_sound (by decide) hh) hcap
  · exact ec.imp (fun hh => by simpa using negExp_sound (by decide) hh) hcap

end Row
end MaynardTaoAnalytic.Tail
