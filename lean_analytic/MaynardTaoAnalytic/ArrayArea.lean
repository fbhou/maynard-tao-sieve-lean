module

public import MaynardTaoAnalytic.BiPolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact integration at polynomial endpoints with a common
denominator. Factorials are chosen from the array length. -/
open Set Certificate
namespace Grid

def substRow (v : Z.Poly) (d : ℕ) : Table → Z.Poly
  | [] => []
  | a::p => Z.add (Z.scale ((d:ℤ)^(p.length+1)) a) (Z.times v (substRow v d p))

lemma substRow_eval (v : Z.Poly) (d : ℕ) (hd : 0 < d) (p : Table) (x : ℝ) :
    Z.val x (substRow v d p) = (d:ℝ)^p.length*val x (Z.val x v/d) p := by
  induction p with
  | nil => simp [val,Z.val,substRow]
  | cons a p ih =>
    rw [substRow,Z.val_add,Z.val_scale,Z.val_times,ih,val,List.length_cons,pow_succ]
    push_cast;field_simp;ring

lemma primitive_len (p : Table) (n i : ℕ) : (primitive n i p).length = p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => rw [primitive,List.length_cons,List.length_cons,ih]

def incline (p : Table) (h : RP) :=
  RP.make (Z.times h.num (substRow h.num h.den (avg p))) (h.den^(p.length+1)*denom p)

lemma incline_val (p : Table) (h : RP) (x : ℝ) (hh : 0 ≤ h.ev x) :
    (incline p h).ev x = ∫ y in Icc (0:ℝ) (h.ev x),val x y p := by
  have hp : 0 < denom p := Nat.factorial_pos _
  have hd := h.den_pos
  rw [incline,RP.make_val _ (by positivity),Z.val_times,substRow_eval _ _ hd,
    avg_val,Low.scale_unit _ hh]
  have he : (avg p).length = p.length := primitive_len _ _ _
  rw [he,RP.ev]
  unfold Low.I
  have he₂ : (fun u : ℝ => val x (u*(Z.val x h.num/h.den)) p) =
      fun u => val x (Z.val x h.num/h.den*u) p := by funext u;rw [mul_comm u]
  rw [he₂]
  push_cast;field_simp;ring

end Grid

namespace Bi
def from0 (p : Bi) (q : RP) := (Grid.incline p.num q).divide p.den

lemma from0_eval (p : Bi) (q : RP) (x : ℝ) (h : 0 ≤ q.ev x) :
    (p.from0 q).ev x = ∫ y in Icc (0:ℝ) (q.ev x),p.ev x y := by
  rw [from0,RP.ev_divide _ p.den_pos,Grid.incline_val _ _ _ h]
  simp only [ev,integral_div]

def area (p : Bi) (a b : RP) := p.from0 b-p.from0 a

theorem area_eval (p : Bi) (a b : RP) (x : ℝ)
    (ha : 0 ≤ a.ev x) (hb : a.ev x ≤ b.ev x) :
    (p.area a b).ev x = ∫ y in Icc (a.ev x) (b.ev x),p.ev x y := by
  rw [area,RP.ev_sub,from0_eval _ _ _ (ha.trans hb),from0_eval _ _ _ ha,
    row_join (R2.section₂ (f:=p.ev) p.reg x) ha hb,add_sub_cancel_left]

end Bi

end
end MaynardTaoAnalytic.Quartic

