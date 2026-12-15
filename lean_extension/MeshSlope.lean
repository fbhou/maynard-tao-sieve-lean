module

public import MeshShift

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Monotonicity and Lipschitz bounds for the interpolants. -/
variable {f g : ℕ → ℝ} {K x y : ℝ}

lemma line_anti (hf : Antitone f) : Antitone (line f) := by
  intro x y h
  have hi : idx x ≤ idx y := Nat.floor_mono (max_le_max h le_rfl)
  rcases hi.eq_or_lt with he|he
  · rw [line,line,he]
    have ht : frac x ≤ frac y := by
      have h₁ : frac x = max x 0-idx x := rfl
      have h₂ : frac y = max y 0-idx y := rfl
      rw [h₁,h₂,he]
      exact sub_le_sub (max_le_max h le_rfl) le_rfl
    unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (hf (Nat.le_succ (idx y))))]
  exact (mix_le (frac_mem y) le_rfl (hf (Nat.le_succ (idx y)))).trans
    (le_mix (frac_mem x) (hf he.le) (hf he))

lemma abs_max (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  rw [abs_le]
  have h := abs_le.mp (le_refl |x-y|)
  have h₀ := abs_nonneg (x-y)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma line_adjust (f : ℕ → ℝ) (K x : ℝ) :
    line (fun i => f i-K*i) x = line f x-K*max x 0 := by
  have he : (idx x:ℝ)+frac x=max x 0 := by unfold idx frac;ring
  rw [line,line]
  unfold mix
  push_cast
  linarith only [congrArg (K * ·) he]

lemma slide_le (hf : ∀ i,f (i+1)-f i ≤ K) (hx : x ≤ y) :
    line f y-line f x ≤ K*(max y 0-max x 0) := by
  have h : Antitone (fun i : ℕ => f i-K*i) := by
    apply antitone_nat_of_succ_le
    intro i;push_cast;linarith only [hf i]
  have hh := line_anti h hx
  rw [line_adjust,line_adjust] at hh
  linarith only [hh]

lemma slide (hf : ∀ i,|f (i+1)-f i| ≤ K) (hk : 0 ≤ K) (x y : ℝ) :
    |line f x-line f y| ≤ K*|x-y| := by
  have h₀ (a b : ℝ) (h : a ≤ b) : |line f b-line f a| ≤ K*|b-a| := by
    have hl := slide_le (f:=fun i => -f i) (K:=K)
      (fun i => by linarith only [(abs_le.mp (hf i)).1]) h
    have he (t : ℝ) : line (fun i => -f i) t = -line f t := by
      rw [line,line,mix,mix];ring
    rw [he,he] at hl
    have hu := slide_le (f:=f) (fun i => (abs_le.mp (hf i)).2) h
    have hi := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_max b a)) hk
    exact abs_le.mpr ⟨by linarith only [hl,hi],hu.trans hi⟩
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x];exact h₀ x y h
  exact h₀ y x h

lemma slide_bdd (hf : ∀ i,|f i| ≤ K) (hk : 0 ≤ K) (x y : ℝ) :
    |line f x-line f y| ≤ 2*K*|x-y| := by
  refine slide ?_ (by positivity) x y
  intro i
  exact (abs_sub _ _).trans (by linarith only [hf (i+1),hf i])

lemma slide_values (h : ∀ i,|f i-g i| ≤ K) (x : ℝ) :
    |line f x-line g x| ≤ K := by
  rw [line,line,mix_sub,abs_le]
  exact ⟨le_mix (frac_mem _) (abs_le.mp (h _)).1 (abs_le.mp (h _)).1,
    mix_le (frac_mem _) (abs_le.mp (h _)).2 (abs_le.mp (h _)).2⟩

lemma line_cont (hf : ∀ i,|f i| ≤ K) (hk : 0 ≤ K) : Continuous (line f) := by
  have h : LipschitzWith ⟨2*K,by positivity⟩ (line f) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact slide_bdd hf hk x y
  exact h.continuous

end
end XorOpenProblems.PriceTable
