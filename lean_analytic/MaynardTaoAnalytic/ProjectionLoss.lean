module

public import MaynardTaoAnalytic.ProjectionMoment

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Control the error of the common direction on every section.
The proof transfers a polynomial bound to the exact ground state. -/
open Set Certificate Relative

lemma section_reg {q : Binary} (hq : R2 q) (t : ℝ) : R2 (channel q t) :=
  fun hy hz => channel_reg hq (BFn.const _) hy hz

lemma error_slice {q : Binary} (hq : R2 q) (t : ℝ) : R2 (error2 q t) :=
  fun hy hz => error_reg hq (BFn.const _) hy hz

lemma polynomial_loss {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    wedge (1-t) (fun y z => error2 small t y z^2) ≤ (18+180*t)/1000 := by
  have hr : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hh := RP.le Test.edge_check hr
  rw [Test.edgePoly,RP.ev_add,RP.ev_sub,RP.ev_mul,RP.ev_mul,RP.ev_nat,
    RP.ev_mul,RP.ev_pow,Test.X0_val ht,Test.X1_val ht,Test.X2_val ht,
    Test.targetEdge,RP.make_val _ (by decide)] at hh
  unfold error2
  rw [wedge_quad axis_reg (section_reg (joint_reg small_reg) t)]
  unfold chosen
  refine hh.trans_eq ?_
  norm_num [Z.val];ring

lemma mix_square {x y : ℝ} (h : |x-y| ≤ 1/5000) :
    x^2 ≤ 201/200*y^2+201/25000000 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hu
  linarith only [hu,sq_nonneg (y-200*(x-y))]

lemma pointwise_loss {q : Binary} (hq : Profile q) {t y z : ℝ} (h : solid t y z) :
    |error2 q t y z - error2 small t y z| ≤ 1/5000 := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨h.1,by linarith [h.2.1,h.2.2.1,h.2.2.2]⟩
  have hs : |stretch y*stretch z| ≤ (14/10)*(14/10) := by
    rw [abs_mul,abs_of_nonneg (by linarith [stretch_one h.2.1] : 0 ≤ stretch y),
      abs_of_nonneg (by linarith [stretch_one h.2.2.1] : 0 ≤ stretch z)]
    exact mul_le_mul (stretch_small (by linarith [ht.1,h.2.2.1,h.2.2.2]))
      (stretch_small (by linarith [ht.1,h.2.1,h.2.2.2]))
      (by linarith [stretch_one h.2.2.1]) (by norm_num)
  have hh : error2 q t y z - error2 small t y z =
      -chosen t*(1-t-y-z)*(q y z-small y z)*(stretch y*stretch z) := by
    unfold error2 channel joint;ring
  rw [hh,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (chosen_range ht).1,
    abs_of_nonneg h.len]
  have he : 1-t-y-z ≤ 1 := by linarith [h.1,h.2.1,h.2.2.1]
  have h₁ := mul_le_mul (chosen_range ht).2 he h.len (by norm_num)
  have h₂ := mul_le_mul h₁ (hq.close h.yz) (abs_nonneg _) (by norm_num)
  exact (mul_le_mul h₂ hs (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem section_loss {q : Binary} (hq : Profile q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    wedge (1-t) (fun y z => error2 q t y z^2) ≤ (20+180*t)/1000 := by
  have hf : R2 (fun y z => error2 q t y z^2) := fun hy hz => (error_slice hq.reg t hy hz).sq
  have hg : R2 (fun y z => 201/200*error2 small t y z^2) :=
    fun hy hz => (BFn.const _).mul (error_slice small_reg t hy hz).sq
  have hl : R2 (fun y z => 201/200*error2 small t y z^2+201/25000000) :=
    fun hy hz => (hg hy hz).add (BFn.const _)
  refine (wedge_mono (g:=fun y z => 201/200*error2 small t y z^2+201/25000000) hf hl (R:=1-t) ?_).trans ?_
  · intro y z hy hz hu
    exact mix_square (pointwise_loss hq ⟨ht.1,hy,hz,by linarith⟩)
  rw [wedge_add hg (r2_const _),wedge_scale,wedge_const (sub_nonneg.mpr ht.2)]
  have he : (1-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  linarith only [he,polynomial_loss ht,ht.2]

end
end MaynardTaoAnalytic.Quartic

