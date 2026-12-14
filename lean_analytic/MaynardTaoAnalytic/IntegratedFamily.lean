module

public import MaynardTaoAnalytic.TetrahedronForm

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exchanges of integration between a fixed simplex and
an independent bounded interval. -/
open Set Relative

lemma exchange_wedge {f : Ternary} (hf : R3 f) (R a b : ℝ) :
    wedge R (fun x y => ∫ t in Icc a b,f t x y) =
      ∫ t in Icc a b,wedge R (f t) := by
  have hj : R2 (fun t x => ∫ y in Icc 0 (R-x),f t x y) := by
    intro α _ t x ht hx
    exact bMoving ((BFn.const _).sub hx) fun hy => hf (ht.comp measurable_fst)
      (hx.comp measurable_fst) hy
  unfold wedge
  rw [swap_rect hj a b 0 R]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    swap_rect (f:=fun y t => f t x y) (fun hy ht => hf ht (BFn.const _) hy) _ _ _ _

lemma exchange_cone {f : ℝ → Ternary} (hf : R4 f) (R a b : ℝ) :
    cone R (fun x y z => ∫ t in Icc a b,f t x y z) =
      ∫ t in Icc a b,cone R (f t) := by
  have hj : R2 (fun t x => wedge (R-x) (f t x)) := by
    intro α _ t x ht hx
    exact bWedge ((BFn.const _).sub hx) fun hy hz =>
      hf ((ht.comp measurable_fst).comp measurable_fst) ((hx.comp measurable_fst).comp measurable_fst) hy hz
  unfold cone
  rw [swap_rect hj a b 0 R]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    exchange_wedge (f:=fun t y z => f t x y z) (fun ht hy hz => hf ht (BFn.const _) hy hz) _ _ _

def sweep (v : ℝ → Ternary) (f : Unary) (x y z : ℝ) :=
  ∫ t in Icc (0:ℝ) 1,f t*v t x y z

def gramForm (v : ℝ → Ternary) (s t : ℝ) := prod3 (v s) (v t)

variable {v : ℝ → Ternary} {f : Unary} {h : Ternary}
lemma R4.slice (hv : R4 v) (s : ℝ) : R3 (v s) :=
  fun hx hy hz => hv (BFn.const s) hx hy hz

lemma sweep_reg (hv : R4 v) (hf : R1 f) : R3 (sweep v f) := by
  intro α _ x y z hx hy hz
  exact bInt 0 1 fun ht => (hf ht).mul (hv ht (hx.comp measurable_fst)
    (hy.comp measurable_fst) (hz.comp measurable_fst))

lemma gramForm_reg (hv : R4 v) : R2 (gramForm v) := by
  intro α _ s t hs ht
  unfold gramForm prod3
  refine bCone (BFn.const 1) fun hx hy hz => ?_
  exact (hv (((hs.comp measurable_fst).comp measurable_fst).comp measurable_fst) hx hy hz).mul
    (hv (((ht.comp measurable_fst).comp measurable_fst).comp measurable_fst) hx hy hz)

lemma sweep_pair (hv : R4 v) (hf : R1 f) (hh : R3 h) :
    prod3 h (sweep v f) = ∫ t in Icc (0:ℝ) 1,f t*prod3 h (v t) := by
  have he : R4 (fun t x y z => h x y z*(f t*v t x y z)) :=
    fun ht hx hy hz => (hh hx hy hz).mul ((hf ht).mul (hv ht hx hy hz))
  unfold prod3 sweep
  simp_rw [← integral_const_mul]
  rw [exchange_cone he]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ =>
    show cone 1 (fun x y z => h x y z*(f t*v t x y z)) = _ by
      rw [← cone_scale];exact cone_congr fun _ _ _ _ _ _ _ => mul_left_comm _ _ _

theorem sweep_square (hv : R4 v) (hf : R1 f) :
    square3 (sweep v f) = pairing (gramForm v) f := by
  rw [← prod3_self,sweep_pair hv hf (sweep_reg hv hf),pairing,sheet]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [prod3_comm,sweep_pair hv hf (hv.slice s),← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by unfold gramForm;ring

end
end MaynardTaoAnalytic.Quartic

