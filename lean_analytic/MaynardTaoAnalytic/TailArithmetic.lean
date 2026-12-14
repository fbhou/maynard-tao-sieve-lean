module

public import MaynardTaoAnalytic.TailChernoff

@[expose] public section

/-! Arithmetic of the finite interval witnesses for Certificate C.
No normalization of fractions is needed. All comparisons use signed
cross-products with positive natural denominators. -/
namespace MaynardTaoAnalytic.Tail
open Real

structure Fr where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Fr

def N (n : ℕ) : Fr := ⟨n,1,by decide⟩
instance (n : ℕ) : OfNat Fr n := ⟨N n⟩
instance : Add Fr := ⟨fun x y => ⟨x.num*y.den+y.num*x.den,x.den*y.den,
    Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Fr := ⟨fun x y => ⟨x.num*y.den-y.num*x.den,x.den*y.den,
    Nat.mul_pos x.pos y.pos⟩⟩
instance : Mul Fr := ⟨fun x y => ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩⟩
instance : Pow Fr ℕ := ⟨fun x k => ⟨x.num^k,x.den^k,Nat.pow_pos x.pos⟩⟩
def divN (x : Fr) (d : ℕ) [NeZero d] : Fr :=
  ⟨x.num,x.den*d, Nat.mul_pos x.pos (Nat.pos_of_ne_zero (NeZero.ne d))⟩
def dec (n : ℕ) := divN (N n) 100000000
def lt (x y : Fr) := decide (x.num*y.den < y.num*x.den)
def le (x y : Fr) := decide (x.num*y.den ≤ y.num*x.den)

noncomputable def val (x : Fr) := (x.num:ℝ) / x.den
noncomputable def grid (n : ℕ) := (n:ℝ)/100000000

@[simp] lemma val_N (n : ℕ) : val (N n) = n := by simp [val, N]
@[simp] lemma val_ofNat (n : ℕ) : val (OfNat.ofNat n : Fr) = n := val_N n
@[simp] lemma val_dec (n : ℕ) : val (dec n) = grid n := by simp [val, dec, divN, N, grid]
@[simp] lemma val_add (x y : Fr) : val (x+y) = val x + val y := by
  change ((x.num*y.den+y.num*x.den:ℤ):ℝ)/((x.den*y.den:ℕ):ℝ) = _
  unfold val; push_cast
  rw [div_add_div _ _ (by exact_mod_cast x.pos.ne') (by exact_mod_cast y.pos.ne')]
  ring
@[simp] lemma val_sub (x y : Fr) : val (x-y) = val x - val y := by
  change ((x.num*y.den-y.num*x.den:ℤ):ℝ)/((x.den*y.den:ℕ):ℝ) = _
  unfold val; push_cast
  have hx := x.pos; have hy := y.pos
  field_simp
@[simp] lemma val_mul (x y : Fr) : val (x*y) = val x * val y := by
  change ((x.num*y.num:ℤ):ℝ)/((x.den*y.den:ℕ):ℝ) = _
  unfold val; push_cast; rw [div_mul_div_comm]
@[simp] lemma val_pow (x : Fr) (k : ℕ) : val (x^k) = val x ^ k := by
  change ((x.num^k:ℤ):ℝ)/((x.den^k:ℕ):ℝ) = _
  unfold val; push_cast; rw [div_pow]
@[simp] lemma val_div (x : Fr) (k : ℕ) [NeZero k] : val (divN x k) = val x / k := by
  change (x.num:ℝ)/((x.den*k:ℕ):ℝ) = _
  unfold val; push_cast; rw [div_div]
@[simp] lemma le_iff (x y : Fr) : le x y = true ↔ val x ≤ val y := by
  have hx := x.pos; have hy := y.pos
  rw [le, decide_eq_true_eq, val, val, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
@[simp] lemma lt_iff (x y : Fr) : lt x y = true ↔ val x < val y := by
  have hx := x.pos; have hy := y.pos
  rw [lt, decide_eq_true_eq, val, val, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

def logPoly (z : Fr) := N 2*(z+divN (z^3) 3+divN (z^5) 5+divN (z^7) 7)
def f2 (s : Fr) := divN (N 255) 1000*s + divN (N 3895) 1000
def f3 (s : Fr) := divN (N 85) 1000*(s+N 1)*(s+N 2)+divN (N 182) 100*(s+N 1)+N 1
def f4 (s : Fr) := divN (N 2125) 100000*(s+N 1)*(s+N 2)*(s+N 3)
  +divN (divN (N 364) 100) 6*(s+N 1)*(s+N 2)+divN (s+N 3) 2
def f5 (s : Fr) := divN ((s+N 1)*(s+N 2)*(s+N 3)*(s+N 4)*(s+N 5)) 120

@[simp] lemma val_logPoly (x : Fr) : val (logPoly x) = logLower (val x) := by
  simp only [logPoly, logLower, val_add, val_mul, val_N, val_pow, val_div, Nat.cast_ofNat]
@[simp] lemma val_f2 (x : Fr) : val (f2 x) = C2 (val x) := by
  norm_num [f2,C2]
@[simp] lemma val_f3 (x : Fr) : val (f3 x) = C3 (val x) := by
  norm_num [f3,C3]
@[simp] lemma val_f4 (x : Fr) : val (f4 x) = C4 (val x) := by
  norm_num [f4,C4]
@[simp] lemma val_f5 (x : Fr) : val (f5 x) = C5 (val x) := by
  norm_num [f5,C5]

/-- Verify exp(-T a/b) ≤ y with a fourth power of a Taylor minorant. -/
def negExpCheck (T a b y : ℕ) := decide
  (100000000*(87178291200*(4*100000000*b)^14)^4 ≤
    y*(expNumerator (T*a) (4*100000000*b))^4)

lemma negExp_sound {T a b y : ℕ} (hb : 0 < b) (h : negExpCheck T a b y = true) :
    exp (-grid T * ((a:ℝ)/b)) ≤ grid y := by
  rw [negExpCheck, decide_eq_true_eq] at h
  have hpow := pow_le_pow_left₀ (by positivity)
    (expNumerator_le (T*a) (4*100000000*b) (by positivity)) 4
  rw [div_pow, ← exp_nat_mul] at hpow
  have he : 1 ≤ grid y * exp (grid T*((a:ℝ)/b)) := by
    have hr : 4 * ((↑(T*a:ℕ):ℝ)/↑(4*100000000*b:ℕ)) = grid T*((a:ℝ)/b) := by
      unfold grid; push_cast; field_simp
      ring
    rw [← hr, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by unfold grid; positivity))
    unfold grid
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h
  rw [neg_mul, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  exact he

def rateCheck (K r : ℕ) := decide
  (1000*K*(87178291200*100000000^14) ≤ 666*100000000*expNumerator r 100000000)

lemma rate_sound {K r : ℕ} (h : rateCheck K r = true) : grid K ≤ 0.666 * exp (grid r) := by
  rw [rateCheck, decide_eq_true_eq] at h
  have he := expNumerator_le r 100000000 (by decide)
  unfold grid
  rw [Nat.cast_ofNat] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [show (0.666:ℝ)=666/1000 by norm_num, div_mul_div_comm,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  linarith

end Fr
end MaynardTaoAnalytic.Tail
