module

public import MaynardTaoAnalytic.RadialIntegrals
public import MaynardTaoAnalytic.CyclicRows

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The orbit expansion of the Gram moments, followed by the
conversion of the arithmetic checks. -/
open Grid Certificate Relative
namespace Angular

lemma S_sym (i : ℕ) : S3 (S i) := by
  refine ⟨reg_S _,?_,?_⟩
  · intro x y z;unfold S;rw [small_flip y x];ring
  intro x y z;unfold S;rw [small_flip z x,small_flip y x];ring

lemma moment_expansion (R : ℝ) (i j k : ℕ) :
    moment R i j k = 3*cone R (diag R i j k)+6*cone R (cross R i j k) := by
  let a := fun x y z => (R-x-y-z)^k*x^i*small y z
  let b := fun x y z => x^j*small y z
  have ha : RowSym a := by
    refine ⟨fun hx hy hz => ?_,fun x y z => ?_⟩
    · exact ((bPow ((((BFn.const R).sub hx).sub hy).sub hz) _).mul (bPow hx _)).mul
        (small_reg hy hz)
    unfold a;rw [sub_right_comm (R-x),small_flip y z]
  have hb : RowSym b := ⟨fun hx hy hz => (bPow hx _).mul (small_reg hy hz),
    fun x y z => by unfold b;rw [small_flip y z]⟩
  have hf : (fun x y z => (R-x-y-z)^k*S i x y z*S j x y z) =
      fun x y z => turns a x y z*turns b x y z := by
    funext x y z
    unfold turns a b S
    rw [small_flip z x,show R-y-z-x=R-x-y-z by ring,show R-z-x-y=R-x-y-z by ring]
    ring
  have hd : (fun x y z => a x y z*b x y z) = diag R i j k := by
    funext x y z;unfold a b diag;ring
  have hc : (fun x y z => a x y z*b y x z) = cross R i j k := by
    funext x y z;unfold a b cross;ring
  rw [moment,hf,cone_turns_both ha hb,hd,hc]

lemma moment_swap (R : ℝ) (i j k : ℕ) : moment R i j k = moment R j i k := by
  unfold moment
  exact cone_congr fun _ _ _ _ _ _ _ => mul_right_comm _ _ _

theorem combined_eval {R : ℝ} (hr : 0 ≤ R) (i j k : ℕ) (h : i+j+k ≤ 6) :
    (combined i j k).ev R = moment R i j k := by
  have hp : 0 < unitD := Nat.factorial_pos _
  have hq : 0 < capD := Nat.factorial_pos _
  have hd : 0 < denG := by decide
  rw [combined,RP.make_val _ (by positivity),Z.val_add,Z.val_scale,Z.val_scale,
    Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_ofNat,
    mul_assoc (3:ℝ),single_integral hr h,cross_integral hr h,
    moment_expansion,Nat.cast_mul,Nat.cast_mul]
  field_simp

end Angular

end
end MaynardTaoAnalytic.Quartic

