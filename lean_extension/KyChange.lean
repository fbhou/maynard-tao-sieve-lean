module

public import KyJacobian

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

/-! Two-coordinate volume formula. The integrand can have jumps at
the edge of the simplex. -/
variable {q : ℝ} {F G : ℝ → ℝ → ℝ}

lemma same_window {a b : ℝ} (ha : 0 ≤ a) (hb : a/2 ≤ b)
    (g : ℝ → ℝ) (hs : ∀ x,g x ≠ 0 → x ∈ Icc 0 (a/2)) :
    (∫ x in Icc 0 a,g x) = ∫ x in Icc 0 b,g x := by
  have h (t : ℝ) (ht : a/2 ≤ t) : (∫ x,g x) = ∫ x in Icc 0 t,g x :=
    zero_extend_int measurableSet_Icc fun x hx => not_ne_iff.mp fun h =>
      hx ⟨(hs x h).1,(hs x h).2.trans ht⟩
  exact (h _ (by linarith)).symm.trans (h _ hb)

lemma square_congr (h : ∀ u ∈ Icc 0 q,∀ v ∈ Icc 0 q,F u v = G u v) :
    squareInt q F = squareInt q G := by
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  exact setIntegral_congr_fun measurableSet_Icc (h u hu)

lemma first_pass (hq₀ : 0 ≤ q) (hq : q ≤ 1/8)
    (hf : BFn (fun p : ℝ × ℝ => F p.1 p.2))
    (hs : ∀ x y,F x y ≠ 0 → x ∈ Icc 0 (q/2) ∧ y ∈ Icc 0 (q/2)) :
    squareInt q F = ∫ u in Icc 0 q,∫ y in Icc 0 q,(1-y)*F ((1-y)*u) y := by
  let μ := volume.restrict (Icc 0 q)
  have hi := hf.int (μ.prod μ)
  rw [squareInt,integral_integral_swap hi]
  have h₁ : (∫ y in Icc 0 q,∫ x in Icc 0 q,F x y) =
      ∫ y in Icc 0 q,∫ u in Icc 0 q,(1-y)*F ((1-y)*u) y := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have h₀ : q/2 ≤ (1-y)*q := by
      linarith only [mul_le_mul_of_nonneg_right
        (show 1/2 ≤ 1-y by linarith only [hy.2,hq]) hq₀]
    rw [same_window hq₀ h₀ (fun x => F x y) (fun x h => (hs x y h).1),
      Low.scale_interval _ hq₀ (by linarith only [hq,hy.2]),integral_const_mul]
  rw [h₁]
  have h : Integrable (fun p : ℝ × ℝ => (1-p.1)*F ((1-p.1)*p.2) p.1) (μ.prod μ) := by
    have hb := (hf.comp (u:=fun p : ℝ × ℝ => ((1-p.1)*p.2,p.1)) (by fun_prop)).int (μ.prod μ)
    have he : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),‖1-p.1‖ ≤ 1 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Icc 0 q) measurableSet_Icc)] with p hp
      change p.1 ∈ Icc 0 q at hp
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hp.1,hp.2]
    exact hb.bdd_mul (f:=fun p : ℝ × ℝ => 1-p.1) (by fun_prop) he
  exact integral_integral_swap h

theorem change_square (hq₀ : 0 ≤ q) (hq : q ≤ 1/8)
    (hf : BFn (fun p : ℝ × ℝ => F p.1 p.2))
    (hs : ∀ x y,F x y ≠ 0 → x ∈ Icc 0 (q/2) ∧ y ∈ Icc 0 (q/2)) :
    squareInt q F = squareInt q
      (fun u v => jac u v * F (ins u v) (ins v u)) := by
  rw [first_pass hq₀ hq hf hs,squareInt]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hv : q ∈ Icc 0 q := ⟨hq₀,le_rfl⟩
  rw [same_window hq₀ (ins_range hq hv hu).1
    (fun y => (1-y)*F ((1-y)*u) y) (fun y he => (hs _ _ (right_ne_zero_of_mul he)).2),
    mobius_sub hq hu]
  refine setIntegral_congr_fun measurableSet_Icc fun v hz => ?_
  rw [ins_eq hq hu hz,ins_formula hq hu hz,jac]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

end
end XorOpenProblems.Ky
