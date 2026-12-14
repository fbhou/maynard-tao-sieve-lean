module

public import MaynardTaoAnalytic.LinkMoments

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Nested Horner evaluation of the bilinear array. The two
indices count powers in different fibers. -/
open Set Relative Grid Certificate
namespace Interaction

def columnFn (v : Table) (t : ℝ) (j : ℕ) (x : ℝ) := x^j*val t x v

lemma columnFn_reg (v : Table) (t : ℝ) (j : ℕ) : R1 (columnFn v t j) :=
  fun hx => (bPow hx j).mul (reg_val v (BFn.const t) hx)
lemma power_reg (i : ℕ) : R1 (fun x => x^i) := fun hx => bPow hx i

lemma next_column {f : Unary} (hf : R1 f) (R t : ℝ) (b : Z.Poly) (v : Table) (j : ℕ) :
    link R f (columnFn (b::v) t j) =
      Z.val t b*link R f (fun z => z^j)+link R f (columnFn v t (j+1)) := by
  rw [← link_step (g:=fun z => z^j) _ _ hf (power_reg j) (columnFn_reg _ _ _)]
  congr 1
  funext z;unfold columnFn;rw [val];ring

variable {s t : ℝ}

lemma row_identity (h : 0 ≤ 1-s-t) (a : Z.Poly) (v : Table)
    (i j : ℕ) (hn : i+j+v.length ≤ 70) :
    (1-s-t)^(i+j+3)*val s t (linkRow i j a v) =
      (digits:ℝ)*sizeD*Z.val s a * link (1-s-t) (fun z => z^i) (columnFn v t j) := by
  induction v generalizing j with
  | nil =>
    have he : columnFn [] t j = fun _ => 0 := by funext;simp [columnFn,val]
    simp only [he,link_zero,linkRow,val,mul_zero]
  | cons b v ih =>
    rw [List.length_cons] at hn
    have hi := ih (j+1) (by omega)
    rw [show i+(j+1)+3=i+j+3+1 by omega,pow_succ] at hi
    simp only [linkRow,val_add,slack_val,val_scale,sep_val,
      cTerm_cast i j (by omega),dTerm_cast i j (by omega)]
    rw [next_column (f:=fun z => z^i) (power_reg i),link_power h]
    linear_combination hi

lemma joint_identity (h : 0 ≤ 1-s-t) (p q : Table)
    (i : ℕ) (hn : i+p.length+q.length ≤ 70) :
    (1-s-t)^(i+3)*val s t (links q i p) = (digits:ℝ)*sizeD*
      link (1-s-t) (columnFn p s i) (fun z => val t z q) := by
  have hg : R1 (fun z => val t z q) := fun hz => reg_val q (BFn.const _) hz
  induction p generalizing i with
  | nil =>
    have he : columnFn [] s i = fun _ => 0 := by funext;simp [columnFn,val]
    rw [link_comm _ (columnFn_reg _ _ _) hg,he,link_zero,links,val,mul_zero,mul_zero]
  | cons a p ih =>
    rw [List.length_cons] at hn
    have hi := ih (i+1) (by omega)
    rw [show i+1+3=i+3+1 by omega,pow_succ] at hi
    have hh := row_identity h a q i 0 (by omega)
    rw [Nat.add_zero,show columnFn q t 0 = (fun z => val t z q) by funext;simp [columnFn]] at hh
    rw [links,val_add,slack_val,link_comm _ (columnFn_reg _ _ _) hg,next_column hg,
      link_comm (g:=fun z => z^i) _ hg (power_reg i),link_comm _ hg (columnFn_reg _ _ _)]
    linear_combination hi+hh

end Interaction

end
end MaynardTaoAnalytic.Quartic

