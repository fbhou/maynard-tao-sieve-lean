module

public import MaynardTaoAnalytic.FiberAndRadiusBounds

@[expose] public section

/-! Paper IV, strict negativity. A quantitative dual-fiber proof.
The two empirical moments use y=x/(x+a s), where s is the slack and
a=1/n. For a deleted coordinate i the new slack is s+x_i. -/
namespace MaynardTaoAnalytic.Deficit
open Finset
open scoped Classical
noncomputable section

def quant (a s x : ℝ) := x/(x+a*s)
def frac (s x : ℝ) := x/(x+s)
def curve (t : ℝ) := t*(1-t)
def gate (A B : ℝ) := max 0 (A+B/2-13/24)
def bump (t : ℝ) := max 0 (t-1/2) * max 0 (7/8-t)
def mainTerm (A B y : ℝ) := (A-1/2)*(y-1/2)+(B-1/6)*(curve y-1/6)

variable {a s x : ℝ}

lemma curve_bounds (ht : 0 ≤ x ∧ x ≤ 1) : 0 ≤ curve x ∧ curve x ≤ 1 := by
  unfold curve
  exact ⟨mul_nonneg ht.1 (by linarith [ht.2]),by nlinarith [ht.2]⟩

lemma quant_bounds (ha : 0 < a) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ quant a s x ∧ quant a s x ≤ 1 := by
  unfold quant
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩

lemma frac_bounds (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ frac s x ∧ frac s x ≤ 1 := by
  simpa only [quant,one_mul,frac] using quant_bounds (a := 1) one_pos hs hx

lemma frac_mul (hs : 0 ≤ s) (hx : 0 ≤ x) : (x+s)*frac s x = x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,frac]
  exact mul_div_cancel₀ _ (by positivity : x+s ≠ 0)

lemma quant_change {z : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (x+s)*|quant a s z-quant a (s+x) z| ≤ x := by
  rcases hz.eq_or_lt with h|h
  · simpa [← h,quant] using hx
  have he : quant a (s+x) z ≤ quant a s z :=
    div_le_div_of_nonneg_left hz (by positivity) (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  unfold quant
  field_simp
  nlinarith [mul_nonneg (mul_nonneg ha.le hx) (show 0 ≤ a*s*(s+x) by positivity),
    mul_nonneg hx (sq_nonneg z), show 0 ≤ x*a*s*z by positivity]

lemma curve_change {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    |curve u-curve v| ≤ |u-v| := by
  rw [show curve u-curve v = (u-v)*(1-u-v) by unfold curve; ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hu.2,hv.2], by linarith [hu.1,hv.1]⟩)

lemma quant_increase {z : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hx : s ≤ x) (hz : 0 ≤ z) :
    quant a (s+x) z + curve (quant a (s+x) z)/2 ≤ quant a s z := by
  rcases hz.eq_or_lt with h|h
  · simp [← h,quant,curve]
  have hx0 := hs.trans hx
  unfold curve quant
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ a*z by positivity),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ a^2*(s+x) by positivity),
    show 0 ≤ a^2*x*(s+x) by positivity]

lemma frac_compare {z : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    frac (s+x) z ≤ frac s z ∧
      (frac s x ≤ 7/8 → (frac s z)^2 ≤ 64*(frac (s+x) z)^2) := by
  rcases hz.eq_or_lt with h|h
  · simp [← h,frac]
  refine ⟨div_le_div_of_nonneg_left hz (by positivity) (by linarith), fun ht => ?_⟩
  have he := mul_le_mul_of_nonneg_left ht (add_nonneg hx hs)
  rw [frac_mul hs hx] at he
  have hle : frac s z ≤ 8*frac (s+x) z := by
    unfold frac
    field_simp
    linarith
  have hsq := pow_le_pow_left₀ (frac_bounds hs hz).1 hle 2
  linarith

variable {n : ℕ}

def avg (a : ℝ) (f : Fin n → ℝ) := a * ∑ j, f j
def meanY (a s : ℝ) (x : Fin n → ℝ) := avg a (fun j => quant a s (x j))
def meanV (a s : ℝ) (x : Fin n → ℝ) := avg a (fun j => curve (quant a s (x j)))
def loadSq (s : ℝ) (x : Fin n → ℝ) := ∑ j, (frac s (x j))^2

variable {v : Fin n → ℝ}

lemma avg_bounds (ha : 0 < a) (han : a*n = 1)
    {f : Fin n → ℝ} (h : ∀ j, 0 ≤ f j ∧ f j ≤ 1) : 0 ≤ avg a f ∧ avg a f ≤ 1 := by
  refine ⟨mul_nonneg ha.le (sum_nonneg fun i _ => (h i).1), ?_⟩
  have hs := sum_le_sum (s := univ) (fun i _ => (h i).2)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one] at hs
  exact (mul_le_mul_of_nonneg_left hs ha.le).trans_eq han

lemma avg_change {f g : Fin n → ℝ} (ha : 0 < a) (han : a*n = 1)
    (hs : 0 ≤ s) (hv : ∀ i, 0 ≤ v i) (i : Fin n)
    (h : ∀ j, (v i+s)*|f j-g j| ≤ v i + if j = i then v i+s else 0) :
    (v i+s)*|avg a f-avg a g| ≤ v i + a*(v i+s) := by
  unfold avg
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos ha, mul_left_comm]
  have h1 := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun j => f j - g j) univ)
    (add_nonneg (hv i) hs)
  rw [Finset.mul_sum] at h1
  have h2 := h1.trans (sum_le_sum (s := univ) fun j _ => h j)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq',
    ite_eq_left (mem_univ _)] at h2
  exact (mul_le_mul_of_nonneg_left h2 ha.le).trans_eq (by rw [mul_add, ← mul_assoc, han, one_mul])

def dropCoord (v : Fin n → ℝ) (i : Fin n) := Function.update v i 0

lemma drop_nn (hv : ∀ i, 0 ≤ v i) (i j : Fin n) : 0 ≤ dropCoord v i j := by
  by_cases h : j = i
  · simp [dropCoord,h]
  · simp [dropCoord,h,hv]

lemma means_change (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s)
    (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    (v i+s)*|meanY a s v-meanY a (s+v i) (dropCoord v i)| ≤ v i + a*(v i+s) ∧
    (v i+s)*|meanV a s v-meanV a (s+v i) (dropCoord v i)| ≤ v i + a*(v i+s) := by
  constructor <;> apply avg_change ha han hs hv i <;> intro j
  · by_cases h : j = i
    · subst j
      simp only [dropCoord, Function.update_self, quant, zero_div, sub_zero, ↓reduceIte]
      have hu := quant_bounds ha hs (hv i)
      change (v i+s)*|quant a s (v i)| ≤ _
      rw [abs_of_nonneg hu.1]
      linarith [mul_le_of_le_one_right (add_nonneg (hv i) hs) hu.2,hv i]
    simp only [h, dropCoord, Function.update_of_ne h, ↓reduceIte, add_zero]
    exact quant_change ha hs (hv i) (hv j)
  · by_cases h : j = i
    · subst j
      have hu := curve_bounds (quant_bounds ha hs (hv i))
      have h0 : curve (quant a (s+v i) (dropCoord v i i)) = 0 := by simp [dropCoord,curve,quant]
      rw [h0, sub_zero, abs_of_nonneg hu.1, ite_eq_left rfl]
      linarith [mul_le_of_le_one_right (add_nonneg (hv i) hs) hu.2,hv i]
    simp only [h, dropCoord, Function.update_of_ne h, ↓reduceIte, add_zero]
    exact (mul_le_mul_of_nonneg_left (curve_change (quant_bounds ha hs (hv j))
      (quant_bounds ha (add_nonneg hs (hv i)) (hv j))) (add_nonneg (hv i) hs)).trans
        (quant_change ha hs (hv i) (hv j))

lemma means_increase (ha : 0 < a) (hs : 0 ≤ s) (hv : ∀ i, 0 ≤ v i)
    (i : Fin n) (ht : 1/2 ≤ frac s (v i)) :
    meanY a (s+v i) (dropCoord v i) + meanV a (s+v i) (dropCoord v i)/2 ≤ meanY a s v := by
  have h := mul_le_mul_of_nonneg_left ht (add_nonneg (hv i) hs)
  rw [frac_mul hs (hv i)] at h
  have hi : s ≤ v i := by linarith
  unfold meanY meanV avg
  rw [mul_div_assoc, sum_div, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) ha.le
  by_cases he : j = i
  · subst j
    have hq := (quant_bounds ha hs (hv i)).1
    simpa [dropCoord, curve, quant] using hq
  simp only [dropCoord, Function.update_of_ne he]
  exact quant_increase ha hs hi (hv j)

lemma loads_change (hs : 0 ≤ s) (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    let P := loadSq s v
    let Q := loadSq (s+v i) (dropCoord v i)
    Q ≤ P ∧ (frac s (v i) ≤ 7/8 → P ≤ 1+64*Q) := by
  intro P Q
  constructor
  · refine sum_le_sum fun j _ => ?_
    by_cases he : j = i
    · subst j; simp [dropCoord,frac,sq_nonneg]
    simp only [dropCoord,Function.update_of_ne he]
    exact pow_le_pow_left₀ (frac_bounds (add_nonneg hs (hv i)) (hv j)).1
      (frac_compare hs (hv i) (hv j)).1 2
  · intro ht
    have h (j : Fin n) : (frac s (v j))^2 ≤
        (if j = i then 1 else 0) + 64*(frac (s+v i) (dropCoord v i j))^2 := by
      by_cases he : j = i
      · subst j
        have hh := frac_bounds hs (hv i)
        rw [ite_eq_left rfl]
        exact (pow_le_one₀ hh.1 hh.2).trans (le_add_of_nonneg_right (by positivity))
      simp only [he, dropCoord, Function.update_of_ne he, ↓reduceIte, zero_add]
      exact (frac_compare hs (hv i) (hv j)).2 ht
    have hh := sum_le_sum (s := univ) fun j _ => h j
    simpa only [sum_add_distrib, ← Finset.mul_sum, sum_ite_eq', ite_eq_left (mem_univ _),
      P, Q, loadSq] using hh

end
end MaynardTaoAnalytic.Deficit
