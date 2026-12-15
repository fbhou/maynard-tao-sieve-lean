module

public import MeshAxes
public import MeshTangent

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The rounded payment is a lower bound even for a negative table
entry. In particular neither of the natural subtractions can underflow. -/
def charge (r : Rule) (z : ℝ) := argument (fine r.plus) (fine r.minus) z

lemma denom_eq {t x : ℕ} (ht : fine t ∈ Icc (0:ℝ) 2)
    (hx : decode x ∈ Icc (-(3/10)) 10) :
    ((U*V+t*x-t*U:ℕ):ℝ) = U*(V:ℝ)*(1+fine t*decode x) := by
  have he : (U:ℝ)*V+t*x-t*U = U*(V:ℝ)*(1+fine t*decode x) := by
    unfold fine decode U V
    push_cast
    ring
  have hp : 0 < (U:ℝ) := by norm_num [U]
  have hh := mul_pos (mul_pos hp V_pos) (denom_pos ht hx)
  have h₁ : (t:ℝ)*U ≤ (U:ℝ)*V+t*x := by linarith only [he,hh]
  rw [Nat.cast_sub (show t*U ≤ U*V+t*x by exact_mod_cast h₁)]
  push_cast
  exact he

lemma num_eq {t x d : ℕ} (ht : fine t ∈ Icc (0:ℝ) 2)
    (hx : decode x ∈ Icc (-(3/10)) 10)
    (hd : (d:ℝ) = U*(V:ℝ)*(1+fine t*decode x)) :
    ((d+V*x-V*U:ℕ):ℝ) = (d:ℝ)*(1+F (fine t) (decode x)) := by
  have he : (d:ℝ)+V*x-V*U = (d:ℝ)*(1+F (fine t) (decode x)) := by
    have hp := denom_pos ht hx
    rw [mul_add,mul_one,F,hd,mul_assoc _ (1+fine t*decode x),mul_div_cancel₀ _ hp.ne']
    unfold decode U
    push_cast
    ring
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (F_nn ht hx)
  have h₁ : (V:ℝ)*U ≤ (d:ℝ)+V*x := by linarith only [he,hh]
  rw [Nat.cast_sub (show V*U ≤ d+V*x by exact_mod_cast h₁)]
  push_cast
  exact he

lemma floor_pay (t x w : ℕ) (ht : fine t ∈ Icc (0:ℝ) 2)
    (hx : decode x ∈ Icc (-(3/10)) 10) :
    let d := U*V+t*x-t*U
    ((w*(d+V*x-V*U)/d:ℕ):ℝ) ≤ (w:ℝ)*(1+F (fine t) (decode x)) := by
  intro d
  have hd : (d:ℝ) = U*(V:ℝ)*(1+fine t*decode x) := denom_eq ht hx
  have hp : (0:ℝ) < d := hd.symm ▸
    (mul_pos (mul_pos (show (0:ℝ)<U by norm_num [U]) V_pos) (denom_pos ht hx))
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self (w*(d+V*x-V*U)) d)
  rw [Nat.cast_mul,Nat.cast_mul,num_eq ht hx hd] at h
  apply (mul_le_mul_iff_left₀ hp).mp
  exact h.trans_eq (by ring)

lemma pay_le {r : Rule} {x : ℕ}
    (ht : charge r (decode x) ∈ Icc (0:ℝ) 2) (hx : decode x ∈ Icc (-(3/10)) 10) :
    (pay r x:ℝ)/Q ≤ (r.mass:ℝ)/Q*(1+F (charge r (decode x)) (decode x)) := by
  have eq : charge r (decode x) = fine (if x < U then r.minus else r.plus) := by
    have h : decode x < 0 ↔ x < U := by
      rw [decode,div_lt_iff₀ (by norm_num),zero_mul,sub_lt_zero]
      norm_cast
    simp only [charge,argument,h,apply_ite fine]
  rw [eq] at ht ⊢
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (floor_pay _ x r.mass ht hx) q_pos.le

end
end XorOpenProblems.PriceTable
