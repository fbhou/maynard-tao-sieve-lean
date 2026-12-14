module

public import MaynardTaoAnalytic.ArrayPrimitive
public import MaynardTaoAnalytic.ArrayShift
public import MaynardTaoAnalytic.CosineBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! From integer arrays to pointwise bounds on the closed triangle. -/
open Set Certificate
namespace Grid

def within (p : Table) (a b : ℤ) :=
  decide (b * radius (unit p) ≤ a * factor (unit p))

lemma on_triangle {p : Table} {a b : ℤ} (h : within p a b = true) (hb : 0 ≤ b)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) :
    (b:ℝ)*|val x y p| ≤ a := by
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Icc (0:ℝ) 1,(1-x)*t=y := by
    by_cases hh : x=1
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    have hp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne (by linarith) hh)
    exact ⟨y/(1-x),⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩,mul_div_cancel₀ _ hp.ne'⟩
  have hh := cosine_bound (unit p) (x:=x) ⟨hx,by linarith⟩ ht
  rw [unit_val,he] at hh
  rw [within,decide_eq_true_eq] at h
  have hg : (b:ℝ)*radius (unit p) ≤ (a:ℝ)*factor (unit p) := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (factor_pos (unit p))
  linarith only [hg,mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ b by exact_mod_cast hb)]

lemma identical {p q : Table} (h : zero (add p (scale (-1) q)) = true) (x y : ℝ) :
    val x y p = val x y q := by
  have hh := val_zero x y h
  rw [val_add,val_scale] at hh
  push_cast at hh;linarith

def segment (q : ℝ → ℝ → ℝ) (x y : ℝ) := (1-x-y)*q x y
def leg (q : ℝ → ℝ → ℝ) (x y : ℝ) :=
  ∫ t in Icc (0:ℝ) 1,segment q x (t*(1-x-y))
def step (q : ℝ → ℝ → ℝ) (x y : ℝ) := segment q x y + leg q x y + leg q y x

def transform (p : Table) : Table :=
  let l := slack p
  let r := reflect (avg l)
  add (add (scale (denom l) l) r) (swap r)

lemma transform_val (p : Table) (x y : ℝ) :
    val x y (transform p) = denom (slack p) * step (fun a b => val a b p) x y := by
  simp only [transform,val_add,val_swap,val_scale,reflect_val,avg_val,slack_val,
    step,leg,segment,Int.cast_natCast]
  ring

lemma step_div (q : ℝ → ℝ → ℝ) (c x y : ℝ) :
    step (fun a b => q a b / c) x y = step q x y / c := by
  simp only [step,leg,segment,← mul_div_assoc,integral_div,add_div]

end Grid

end
end MaynardTaoAnalytic.Quartic

