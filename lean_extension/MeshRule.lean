module

public import MeshPay
public import MeshParcels

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Soundness of the interval, mass and centering tests on each rule. -/
variable {i k cap : ℕ} {r : Rule} {p : Parcel} {z : ℝ}

lemma cast_center {a b m j : ℕ} (ha : a ≤ m) (hm : m ≤ j) (hj : j ≤ b) (hb : b ≤ 2*V)
    (hd : (b-m)*(m-a) ≤ (j-m)*(3*V+m-b-a)) : Centered (fine a) (fine b) (fine m) (fine j) := by
  have hp := V_pos
  have ha' : 0 ≤ fine a := fine_nn _
  have hb' : fine b ≤ 2 := by
    rw [fine,div_le_iff₀ hp]
    exact_mod_cast hb
  refine ⟨ha',fine_le ha,fine_le hm,fine_le hj,hb',?_⟩
  have hd' := Nat.cast_le (α:=ℝ) |>.mpr hd
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (hm.trans hj),Nat.cast_sub ha,
    Nat.cast_sub hm,Nat.cast_sub (show a ≤ 3*V+m-b by omega),
    Nat.cast_sub (show b ≤ 3*V+m by omega)] at hd'
  push_cast at hd'
  unfold fine
  field_simp
  linarith only [hd']

lemma cast_mass {x y : ℤ} {w m : ℕ} (h : (w:ℤ)*common ≤ x*Q ∧ y*V ≤ x*m) :
    (w:ℝ)/Q ≤ (x:ℝ)/common ∧ (y:ℝ)/common ≤ fine m*((x:ℝ)/common) := by
  have hv := V_pos
  have hc := common_pos
  rw [div_le_div_iff₀ q_pos hc,fine]
  refine ⟨by exact_mod_cast h.1,?_⟩
  have hh : (y:ℝ)*V ≤ (x:ℝ)*m := by exact_mod_cast h.2
  field_simp
  linarith only [hh]

lemma center_mem {a b m j : ℝ} (h : Centered a b m j) (z : ℝ) :
    argument m j z ∈ Icc (0:ℝ) 2 := by
  obtain ⟨ha,ham,hmj,hjb,hb,_⟩ := h
  unfold argument
  split <;> constructor <;> linarith

lemma rule_lower (hi : i ≤ 400) (hc : cap ≤ i) (hz : z ∈ Icc (-(3/10)) 10)
    (hr : ruleCheck k cap r p=true) :
    r.col ≤ 400 ∧ charge r z ∈ Icc (0:ℝ) 2 ∧
    (r.mass:ℝ)/Q*(1+F (charge r z) z) ≤
      ∫ t in Icc 0 (√(nodeS i)),piece k r.col z t := by
  simp only [ruleCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨hl,ha,hm,hj,hb⟩,hd⟩,hw⟩,hs⟩ := hr
  have h := cast_center ha hm hj hb hd
  have hx := center_mem h z
  refine ⟨hl,hx,?_⟩
  obtain ⟨α,hα,hlow⟩ := affine h hz
  obtain ⟨hw₀,hw₁⟩ := cast_mass hw
  let u := 1+F (charge r z) z + α*fine r.plus
  have hu (x : ℝ) (hx' : x ∈ Icc (fine p.lo) (fine p.hi)) : u-α*x ≤ 1+F x z := by
    unfold u charge
    linarith only [hlow x hx']
  have hg := parcels_lower hi hc hl hz h.2.2.2.2.1 hu hs
  rw [show point 0=0 by simp [point]] at hg
  refine (mul_le_mul_of_nonneg_right hw₀ (F_nn hx hz)).trans (le_trans ?_ hg)
  unfold u charge
  linarith only [mul_le_mul_of_nonneg_left hw₁ hα]

end
end XorOpenProblems.PriceTable
