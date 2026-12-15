module

public import KyGrid

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A common L¹ bound, by integrating a one-variable majorant on
each side. -/
variable {q u v : ℝ} {n : ℕ} {B : ℝ} {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

lemma two_grid (hf : BFn f) (hg : BFn g) (q : ℝ) : Grid q (fun x y => f y+g x) :=
  Grid.global ((hf.comp measurable_snd).add (hg.comp measurable_fst)) _

lemma total_square (hq : 0 ≤ q) (hf : BFn f) (hg : BFn g) :
    squareInt q (fun x y => f y+g x) =
      q*((∫ t in Icc 0 q,f t)+(∫ t in Icc 0 q,g t)) := by
  have h₁ : Grid q (fun _ y => f y) := Grid.global (hf.comp measurable_snd) _
  have h₂ : Grid q (fun x _ => g x) := Grid.global (hg.comp measurable_fst) _
  rw [h₁.sum h₂]
  simp only [squareInt,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal hq,integral_const_mul,mul_add]

lemma K_grid (s : Large B n) : Grid (width B n) (K B n) := by
  refine ⟨?_,8*1*√(freq n)*√(freq n),?_,?_⟩
  · have hw := (win_bdd B n).meas
    unfold K jac remain ins
    fun_prop
  · positivity
  intro x hx y hy
  have hj := jac_bounds s.short hx hy
  have hr := pow_le_one₀ (n:=n+2) (remain_pos s.short hx hy).le (radius_bounds s.short hx hy).2
  have hw (z) : |win B n z| ≤ √(freq n) := by
    rw [abs_of_nonneg (win_limits _ _ _).1]
    exact (win_limits _ _ _).2
  rw [K,abs_mul,abs_mul,abs_mul,abs_of_nonneg hj.1,abs_of_nonneg
    (pow_nonneg (remain_pos s.short hx hy).le _)]
  exact mul_le_mul (mul_le_mul (mul_le_mul hj.2.1 hr (by have := remain_pos s.short hx hy;positivity)
    (by norm_num)) (hw _) (abs_nonneg _) (by norm_num)) (hw _) (abs_nonneg _) (by positivity)

structure Close (B : ℝ) (n : ℕ) (F : ℝ → ℝ → ℝ) : Prop extends Grid (width B n) F where
  tight : ∀ u ∈ Icc 0 (width B n),∀ v ∈ Icc 0 (width B n),
    |F u v-product B n u v| ≤ cost B

lemma close_factor (s : Large B n) (hf : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (hh : ∀ u ∈ Icc 0 (width B n),∀ v ∈ Icc 0 (width B n),
      F u v ∈ Icc (1-2*width B n) 1) :
    Close B n (fun u v => F u v*K B n u v) := by
  have h : Grid (width B n) F := by
    refine ⟨hf,1,zero_le_one,fun u hu v hv => ?_⟩
    exact abs_le.mpr ⟨by linarith only [(hh u hu v hv).1,s.short],(hh u hu v hv).2⟩
  exact ⟨h.mul (K_grid s),fun u hu v hv => kernel_diff s hu hv (hh u hu v hv)⟩

lemma close_K (s : Large B n) : Close B n (K B n) := by
  refine ⟨K_grid s,fun u hu v hv => ?_⟩
  simpa only [one_mul] using kernel_diff s hu hv
    (show (1:ℝ) ∈ Icc (1-2*width B n) 1 from ⟨by linarith only [s.pos],le_rfl⟩)

lemma close_left (s : Large B n) : Close B n (fun u v => (1-ins u v)*K B n u v) := by
  apply close_factor s (by unfold ins;fun_prop)
  intro u hu v hv
  have h := ins_mem s.short hu hv
  exact ⟨by linarith only [h.2,s.pos],sub_le_self _ h.1⟩

lemma close_right (s : Large B n) : Close B n (fun u v => (1-ins v u)*K B n u v) := by
  apply close_factor s (by unfold ins;fun_prop)
  intro u hu v hv
  have h := ins_mem s.short hv hu
  exact ⟨by linarith only [h.2,s.pos],sub_le_self _ h.1⟩

lemma close_rest (s : Large B n) : Close B n (fun u v => remain u v*K B n u v) :=
  close_factor s (by unfold remain ins;fun_prop) (fun _ hu _ hv => radius_bounds s.short hu hv)

end
end XorOpenProblems.Ky
