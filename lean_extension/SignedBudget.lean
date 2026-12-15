module

public import SignedJump

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A telescoping estimate on every geometric sequence of cutoffs. -/
variable {n : ℕ} {lam r t x : ℝ} {f : CSimplex (n+2)}

def amount (lam : ℝ) (f : CSimplex (n+2)) (t : ℝ) (U V : Vec (n+1) → ℝ) :=
  16*E lam (layer f t) (layer f t) +
  Mk_val (n+1)*t*(mass U-4*mass (U-V)) - 16*E lam V V

structure Cover (f : CSimplex (n+2)) (t : ℝ) (U V : Vec (n+1) → ℝ) : Prop where
  major : Fit (1-t) U
  aux : Fit (1-t) V
  pos : ∀ y,0 ≤ V y
  dom : ∀ y,|layer f t y| ≤ U y

lemma start (f : CSimplex (n+2)) (lam : ℝ) (ht : 0 ≤ t) :
    ∃ U V, Cover f t U V ∧ 0 ≤ amount lam f t U V := by
  let U := fun y => |layer f t y|
  have hU : Fit (1-t) U := fit_abs (layer_fit _ _)
  refine ⟨U,U,⟨hU,hU,fun _ => abs_nonneg _,fun _ => le_rfl⟩,?_⟩
  have h₀ : mass (U-U) = 0 := by simp [mass]
  have hx := E_abs lam (layer_fit f t)
  have h₁ := mul_nonneg (mul_nonneg (Mk_val_nonneg (n+1)) ht) (mass_pos U)
  rw [amount,h₀]
  change E lam U U ≤ _ at hx
  linarith only [hx,h₁]

lemma finish (hf : Above lam f) (ht : 0 ≤ t) (ht' : t < 1) {U V : Vec (n+1) → ℝ}
    (h : Cover f t U V) : amount lam f t U V ≤ 16*lam := by
  have hv := E_lower hf.strict.le ht' h.aux
  have hb := mul_le_mul_of_nonneg_left (mass_pair h.major h.aux)
    (mul_nonneg (Mk_val_nonneg (n+1)) ht)
  rw [amount]
  linarith only [hv,hb,hf.energy_le ht]

lemma Cover.advance {U V : Vec (n+1) → ℝ} (h : Cover f t U V)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let w := fun y => |layer f (r*t) y-layer f t y|
    Cover f (r*t) (U+w) (w+r • V) := by
  intro w
  have hst := mul_le_of_le_one_left ht hr'
  have hle := sub_le_sub_left hst 1
  have hw : Fit (1-r*t) w :=
    fit_abs (fit_sub (layer_fit f (r*t)) ((layer_fit f t).widen hle))
  refine ⟨fit_add (h.major.widen hle) hw, fit_add hw ((h.aux.widen hle).scale _),
    fun y => add_nonneg (abs_nonneg _) (mul_nonneg hr (h.pos y)),fun y => ?_⟩
  change |layer f (r*t) y| ≤ U y + |layer f (r*t) y-layer f t y|
  linarith only [abs_sub_abs_le_abs_sub (layer f (r*t) y) (layer f t y),h.dom y]

lemma advance_cost (hf : Above lam f) (ht : 0 ≤ t) (ht' : t < 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {U V : Vec (n+1) → ℝ} (h : Cover f t U V) :
    let w := fun y => |layer f (r*t) y-layer f t y|
    amount lam f t U V + Mk_val (n+1)*(r*t)*jump (layer f (r*t)) (layer f t)
        ≤ amount lam f (r*t) (U+w) (w+r • V) := by
  intro w
  let m := Mk_val (n+1)
  have hm : 0 ≤ m := Mk_val_nonneg _
  have hs := mul_le_of_le_one_left ht hr'
  have hle := sub_le_sub_left hs 1
  have hv := h.aux.widen (sub_le_self _ ht)
  have hw : Fit 1 w := fit_abs (fit_sub (layer_unit f (r*t)) (layer_unit f t))
  have hd : E lam (w+r • V) (w+r • V) ≤
      (E lam (layer f (r*t)) (layer f (r*t))-E lam (layer f t) (layer f t))+r^2*E lam V V := by
    have hx := E_abs lam (fit_sub (layer_unit f (r*t)) (layer_unit f t))
    rw [hf.energy_change (mul_nonneg hr ht) hs] at hx
    have hc : E lam V w ≤ 0 := hf.change_nonpos (mul_nonneg hr ht) hs h.aux h.pos
    change E lam w w ≤ _ at hx
    rw [E_add_scaled lam hw hv r]
    linarith only [hx,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*r) hc]
  have hj : jump (layer f (r*t)) (layer f t) ≤ mass (U+w)-mass U :=
    jump_bound ((layer_fit _ _).widen hle) (layer_fit _ _) (h.major.widen hle) h.dom
  have h₁ := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ m*(r*t))
  have h₂ := mul_le_mul_of_nonneg_left (update_mass hr hr' h.major h.aux)
    (mul_nonneg hm ht)
  have h₃ := mul_le_mul_of_nonneg_left (E_lower hf.strict.le ht' h.aux)
    (sub_nonneg.mpr (pow_le_one₀ (n:=2) hr hr'))
  unfold m at h₁ h₂
  rw [amount,amount,show U+w-(w+r • V)=U-r • V by abel]
  linarith only [h₁,h₂,h₃,hd]

def changes (f : CSimplex (n+2)) (r t : ℝ) :=
  jump (layer f (r*t)) (layer f t)

lemma along_run (hf : Above lam f) (hr : 0 < r) (hr' : r ≤ 1) (hx : 0 ≤ x) (hx' : x < 1)
    (k : ℕ) :
    ∃ U V,Cover f (r^k*x) U V ∧
      Mk_val (n+1)*r*(∑ i ∈ Finset.range k,r^i*x*changes f r (r^i*x)) ≤
         amount lam f (r^k*x) U V := by
  induction k with
  | zero => simpa using start f lam hx
  | succ k ih =>
    obtain ⟨U,V,h,h₁⟩ := ih
    have ht : 0 ≤ r^k*x := by positivity
    have ht' := (mul_le_of_le_one_left hx (pow_le_one₀ (n:=k) hr.le hr')).trans_lt hx'
    rw [pow_succ',mul_assoc,Finset.sum_range_succ]
    refine ⟨_,_,h.advance ht hr.le hr',?_⟩
    refine le_trans ?_ (advance_cost hf ht ht' hr.le hr' h)
    rw [mul_add]
    exact add_le_add h₁ (le_of_eq (by unfold changes;ring))

theorem geometric (hf : Above lam f) (hr : 0 < r) (hr' : r ≤ 1) (hx : 0 ≤ x) (hx' : x < 1)
    (k : ℕ) :
    Mk_val (n+1)*r*(∑ i ∈ Finset.range k,r^i*x*changes f r (r^i*x)) ≤ 16*lam := by
  obtain ⟨U,V,h,hv⟩ := along_run hf hr hr' hx hx' k
  exact hv.trans (finish hf (by positivity)
    ((mul_le_of_le_one_left hx (pow_le_one₀ hr.le hr')).trans_lt hx') h)

end
end XorOpenProblems.Signed
