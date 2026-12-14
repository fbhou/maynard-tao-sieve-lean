module

public import MaynardTaoAnalytic.CompactIntegrals

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The three dimensional operator, in ordinary real coordinates. -/
open Set Relative

def solid (x y z : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1

variable {x y z : ℝ}
lemma solid.xy (h : solid x y z) : tri x y := ⟨h.1,h.2.1,by linarith [h.2.2.1,h.2.2.2]⟩
lemma solid.xz (h : solid x y z) : tri x z := ⟨h.1,h.2.2.1,by linarith [h.2.1,h.2.2.2]⟩
lemma solid.yz (h : solid x y z) : tri y z := ⟨h.2.1,h.2.2.1,by linarith [h.1,h.2.2.2]⟩
lemma solid.turn (h : solid x y z) : solid y z x :=
  ⟨h.2.1,h.2.2.1,h.1,by linarith [h.2.2.2]⟩
lemma solid.rev (h : solid x y z) : solid y x z :=
  ⟨h.2.1,h.1,h.2.2.1,by linarith [h.2.2.2]⟩
lemma solid.right (h : solid x y z) : z ∈ Icc 0 (1-x-y) :=
  ⟨h.2.2.1,by linarith [h.2.2.2]⟩
lemma solid.len (h : solid x y z) : 0 ≤ 1-x-y-z := by linarith [h.2.2.2]
lemma tri.base (h : tri x y) : 0 ≤ 1-x-y := by linarith [h.2.2]
lemma tri.third (h : tri x y) (hz : z ∈ Icc 0 (1-x-y)) : solid x y z :=
  ⟨h.1,h.2.1,hz.1,by linarith [hz.2]⟩
lemma tri.extent (h : tri x y) (hz : z ∈ Icc (0:ℝ) 1) : solid x y (z*(1-x-y)) :=
  h.third ⟨mul_nonneg hz.1 h.base,mul_le_of_le_one_left h.base hz.2⟩

structure S3 (F : Ternary) : Prop where
  reg : R3 F
  flip : ∀ x y z,F x y z = F y x z
  cycle : ∀ x y z,F x y z = F y z x

def lastRow (F : Ternary) (x y : ℝ) := ∫ t in Icc (0:ℝ) (1-x-y),F x y t
def opThree (F : Ternary) (x y z : ℝ) := lastRow F x y+lastRow F x z+lastRow F y z

namespace S3
variable {F G : Ternary}

lemma tail (h : S3 F) (x y z : ℝ) : F x y z = F x z y :=
  (h.cycle x y z).trans ((h.flip y z x).trans (h.cycle x z y).symm)
lemma back (h : S3 F) (x y z : ℝ) : F x y z = F z y x :=
  (h.flip x y z).trans (h.cycle z y x).symm

lemma scale (h : S3 F) (a : ℝ) : S3 (fun x y z => a*F x y z) :=
  ⟨fun hx hy hz => (BFn.const _).mul (h.reg hx hy hz),fun x y z => by rw [h.flip x y z],
    fun x y z => by rw [h.cycle x y z]⟩

lemma sub (h : S3 F) (g : S3 G) : S3 (fun x y z => F x y z-G x y z) :=
  ⟨fun hx hy hz => (h.reg hx hy hz).sub (g.reg hx hy hz),
    fun x y z => by rw [h.flip x y z,g.flip x y z],
    fun x y z => by rw [h.cycle x y z,g.cycle x y z]⟩

lemma plus (h : S3 F) (g : S3 G) : S3 (fun x y z => F x y z+G x y z) :=
  ⟨fun hx hy hz => (h.reg hx hy hz).add (g.reg hx hy hz),
    fun x y z => by rw [h.flip x y z,g.flip x y z],
    fun x y z => by rw [h.cycle x y z,g.cycle x y z]⟩

lemma last_swap (h : S3 F) (x y : ℝ) : lastRow F x y = lastRow F y x := by
  unfold lastRow
  rw [sub_right_comm]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => h.flip x y t

end S3

lemma opThree_scale (a : ℝ) (F : Ternary) (x y z : ℝ) :
    opThree (fun x y z => a*F x y z) x y z = a*opThree F x y z := by
  simp only [opThree,lastRow,integral_const_mul,mul_add]

lemma last_sub {F G : Ternary} (h : R3 F) (g : R3 G) (x y : ℝ) :
    lastRow (fun x y z => F x y z-G x y z) x y = lastRow F x y-lastRow G x y :=
  integral_sub (R1.int (h.section₃ x y) _ _) (R1.int (g.section₃ x y) _ _)

lemma opThree_sub {F G : Ternary} (h : R3 F) (g : R3 G) (x y z : ℝ) :
    opThree (fun x y z => F x y z-G x y z) x y z = opThree F x y z-opThree G x y z := by
  simp only [opThree,last_sub h g];ring

lemma last_nonneg {F : Ternary} (hp : ∀ x y z,solid x y z → 0 ≤ F x y z)
    (h : tri x y) : 0 ≤ lastRow F x y := setIntegral_nonneg measurableSet_Icc fun _ hz => hp _ _ _ (h.third hz)

lemma opThree_nonneg {F : Ternary} (hp : ∀ x y z,solid x y z → 0 ≤ F x y z)
    (h : solid x y z) : 0 ≤ opThree F x y z :=
  add_nonneg (add_nonneg (last_nonneg hp h.xy) (last_nonneg hp h.xz)) (last_nonneg hp h.yz)

end
end MaynardTaoAnalytic.Quartic

