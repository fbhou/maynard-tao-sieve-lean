module

public import KyAssemble

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Parameters of a single comparison. The middle dimension is n+3. -/

def freq (n : ℕ) := dim n*mid n
def width (B : ℝ) (n : ℕ) := 2*B/freq n

structure Large (B : ℝ) (n : ℕ) : Prop where
  base : 0 < B
  high : 16 ≤ mid n
  size : 16*B ≤ mid n

variable {B : ℝ} {n : ℕ}

lemma mid_pos (n : ℕ) : 0 < mid n :=
  (Mk_val_nonneg (n+2)).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self _))

lemma mid_top : Tendsto mid atTop atTop := by
  have h := Real.tendsto_log_atTop.comp dim_top
  have h₁ := sieveConstant_spec.2.1.comp (tendsto_add_atTop_nat 3)
  refine (h.atTop_add h₁).congr fun n => ?_
  simp only [Function.comp_apply,mid,dim]
  ring

lemma freq_pos (n : ℕ) : 0 < freq n := mul_pos (dim_pos n) (mid_pos n)

lemma large_positive (h : 0 < B) : ∀ᶠ n : ℕ in atTop, Large B n := by
  filter_upwards [mid_top.eventually (eventually_ge_atTop (16*B)),
    mid_top.eventually (eventually_ge_atTop 16)] with n he ht
  exact ⟨h,ht,he⟩

lemma large_eventually (h : 1 ≤ B) : ∀ᶠ n : ℕ in atTop, Large B n :=
  large_positive (zero_lt_one.trans_le h)

lemma dim_ge (n : ℕ) : 3 ≤ dim n := by
  unfold dim;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma width_mul (n : ℕ) (B : ℝ) : freq n*width B n = 2*B :=
  mul_div_cancel₀ _ (freq_pos n).ne'

lemma scaled_width (n : ℕ) (B : ℝ) : dim n * width B n = 2*B/mid n := by
  have h₁ := dim_pos n
  have h₂ := mid_pos n
  unfold width freq
  field_simp

lemma width_tiny (B : ℝ) : Tendsto (fun n => dim n * width B n) atTop (𝓝 0) := by
  simp_rw [scaled_width]
  exact tendsto_const_nhds.div_atTop mid_top

lemma Large.bpos (s : Large B n) : 0 < B := s.base
lemma Large.pos (s : Large B n) : 0 < width B n :=
  div_pos (mul_pos (by norm_num) s.bpos) (freq_pos n)

lemma Large.bound (s : Large B n) : dim n*width B n ≤ 1/8 := by
  rw [scaled_width,div_le_iff₀ (mid_pos n)]
  linarith only [s.size]

lemma Large.short (s : Large B n) : width B n ≤ 1/8 :=
  (le_mul_of_one_le_left s.pos.le (by linarith only [dim_ge n] : 1 ≤ dim n)).trans s.bound

lemma shrink_power {x : ℝ} (s : Large B n) (hx : x ∈ Icc 0 (width B n))
    {j : ℕ} (hj : j ≤ n+3) : 1-(1-x)^j ≤ dim n*width B n := by
  have ht := one_add_mul_le_pow (show -2 ≤ -x by linarith only [s.short,hx.2]) j
  rw [←sub_eq_add_neg] at ht
  have he : (j:ℝ) ≤ dim n := Nat.cast_le.mpr hj
  linarith only [ht,mul_le_mul he hx.2 hx.1 (dim_pos n).le]

lemma power_range {x : ℝ} (s : Large B n) (hx : x ∈ Icc 0 (width B n))
    {j : ℕ} (hj : j ≤ n+3) : 1/2 ≤ (1-x)^j ∧ (1-x)^j ≤ 1 := by
  exact ⟨by linarith only [shrink_power s hx hj,s.bound],
    pow_le_one₀ (by linarith only [s.short,hx.2]) (sub_le_self _ hx.1)⟩

end
end XorOpenProblems.Ky
