module

public import MaynardTaoAnalytic.SectionFlux

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite-difference bound needing no derivative of the exact
ground state. All comparisons are uniform up to the faces. -/
open Set Relative
variable {q p : Binary} {B t y z m : ℝ}

def BoundedBy (q : Binary) (B : ℝ) := ∀ {x y},tri x y → |q x y| ≤ B

lemma solid.first_mem (h : solid t y z) : t ∈ Icc (0:ℝ) 1 :=
  ⟨h.1,by linarith [h.2.1,h.2.2.1,h.2.2.2]⟩

lemma solid.tail (h : solid t y z) : solid t z y := h.rev.turn

lemma solid.len_le (h : solid t y z) : 1-t-y-z ≤ 1-t := by linarith [h.2.1,h.2.2.1]

lemma channel_bound (hB : BoundedBy q B) (h : solid t y z) :
    |channel q t y z| ≤ (1-t)*B := by
  rw [channel,abs_mul,abs_of_nonneg h.len]
  exact mul_le_mul h.len_le (hB h.yz) (abs_nonneg _) (sub_nonneg.mpr h.first_mem.2)

lemma short_bound (hb : 0 ≤ B) (hB : BoundedBy q B) (h : solid t y z) :
    |short q t y z| ≤ (1-t)*B := by
  have ht := sub_nonneg.mpr h.first_mem.2
  refine (row_abs h.len (f:=channel q t y) (C:=(1-t)*B) ?_).trans
    (mul_le_of_le_one_left (mul_nonneg ht hb) (by linarith [h.len_le,h.1]))
  intro u hu
  exact channel_bound hB ((h.xy.third ⟨hu.1,by linarith [hu.2,h.2.2.1]⟩))

lemma flux_bound (hb : 0 ≤ B) (hB : BoundedBy q B) (h : solid t y z)
    (hm : 1 ≤ m ∧ m ≤ 2) :
    |flux m q t y z| ≤ 4*(1-t)*B := by
  have hu : |m-(1-t-y-z)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [h.len_le,h.1,hm.1],by linarith [h.len,hm.2]⟩
  have hd : |(m-(1-t-y-z))*channel q t y z| ≤ 2*((1-t)*B) := by
    rw [abs_mul]
    exact mul_le_mul hu (channel_bound hB h) (abs_nonneg _) (by norm_num)
  unfold flux
  exact (abs_sub _ _).trans (by
    linarith only [hd,abs_add_le (short q t y z) (short q t z y),
      short_bound hb hB h,short_bound hb hB h.tail])

lemma short_change (hq : R2 q) (hb : 0 ≤ B) (hB : BoundedBy q B) (h : solid t y z) :
    |short q t y z-short q 0 y z| ≤ 2*t*B := by
  let u := 1-t-y-z
  let v := 1-y-z
  have hu : 0 ≤ u := h.len
  have hv : u ≤ v := by unfold u v;linarith [h.1]
  have hi (t) : R1 (channel q t y) := fun hz => channel_reg hq (BFn.const _) (BFn.const _) hz
  have he : short q t y z-short q 0 y z =
      (∫ s in Icc 0 u,-t*q y s) - ∫ s in Icc u v,channel q 0 y s := by
    unfold short
    rw [sub_zero,row_join (hi 0) hu hv,← sub_sub,← integral_sub
      (R1.int (f:=channel q t y) (hi t) _ _) (R1.int (f:=channel q 0 y) (hi 0) _ _)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun s _ => by unfold channel;ring
  have h₁ : |∫ s in Icc 0 u,-t*q y s| ≤ t*B := by
    refine (row_abs hu (C:=t*B) ?_).trans
      (mul_le_of_le_one_left (mul_nonneg h.1 hb) (by unfold u;linarith [h.len_le,h.1]))
    intro s hs
    rw [abs_mul,abs_neg,abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left (hB ⟨h.2.1,hs.1,by
      unfold v at hv;linarith [hs.2,h.2.2.1]⟩) h.1
  have h₂ : |∫ s in Icc u v,channel q 0 y s| ≤ t*B := by
    rw [show t=v-u by unfold u v;ring]
    apply integral_abs_const hv
    intro s hs
    have hs' : solid 0 y s := ⟨le_rfl,h.2.1,hu.trans hs.1,by unfold v at *;linarith [h.2.2.1,hs.2]⟩
    simpa using channel_bound hB hs'
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

lemma flux_change (hq : R2 q) (hb : 0 ≤ B) (hB : BoundedBy q B) (h : solid t y z)
    (hm : 1 ≤ m ∧ m ≤ 2) :
    |flux m q t y z-flux m q 0 y z| ≤ 6*t*B := by
  let v := (1-t-y-z)+(1-y-z)-m
  have hv : |v| ≤ 2 := by
    unfold v;rw [abs_le]
    constructor <;> linarith [h.len,h.len_le,h.yz.base,rb h.yz,h.1,hm.1,hm.2]
  have hw : |t*v*q y z| ≤ t*2*B := by
    rw [abs_mul,abs_mul,abs_of_nonneg h.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hv h.1) (hB h.yz) (abs_nonneg _) (by linarith [h.1])
  have he : flux m q t y z-flux m q 0 y z =
      t*v*q y z-((short q t y z-short q 0 y z)+(short q t z y-short q 0 z y)) := by
    unfold v flux channel;ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith only [hw,abs_add_le (short q t y z-short q 0 y z) (short q t z y-short q 0 z y),
      short_change hq hb hB h,short_change hq hb hB h.tail])

end
end MaynardTaoAnalytic.Quartic

