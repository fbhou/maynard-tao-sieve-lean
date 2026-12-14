module

public import MaynardTaoAnalytic.AlongSum
public import MaynardTaoAnalytic.SectionMass

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dirichlet moments of the two types of products arising
in the Gram kernel. The denominators include two factors of 10^15. -/
open Set Relative Grid Certificate
namespace Angular

def angular (i j : ℕ) := result (swap coarse) (swap coarse) i j
def capD := (100:ℕ).factorial
def denG : ℕ := 1000000000000000000000000000000
def cap (i j k : ℕ) := 100-(i+j+k+3)
def crossNum (i j k : ℕ) :=
  massArray (cap i j k) 0 (i+j+1) k (angular i j)
def singleNum (i j k : ℕ) :=
  massArray (cap i j k) 0 0 (i+j+k+1) Test.sqArray
def coefficient (i j k : ℕ) :=
  (i+j).factorial*k.factorial*(unitD/(i+j+k+1).factorial)
def combined (i j k : ℕ) : RP :=
  RP.make (Z.add (Z.scale (3*(coefficient i j k:ℤ)) (singleNum i j k))
    (Z.scale 6 (crossNum i j k))) (denG*unitD*capD)

def S (i : ℕ) (x y z : ℝ) :=
  x^i*small y z + y^i*small x z + z^i*small x y

def diag (R : ℝ) (i j k : ℕ) (x y z : ℝ) :=
  (R-x-y-z)^k*x^(i+j)*small y z^2
def cross (R : ℝ) (i j k : ℕ) (x y z : ℝ) :=
  (R-x-y-z)^k*(x^i*small x z)*(y^j*small y z)
def moment (R : ℝ) (i j k : ℕ) :=
  cone R (fun x y z => (R-x-y-z)^k*S i x y z*S j x y z)

lemma denG_val : (denG:ℝ) = (digits:ℝ)^2 := by norm_num [denG,digits]
lemma shape : (swap coarse).length ≤ 22 := by decide +kernel

lemma length_weights (w : ℕ → ℕ) (i : ℕ) (p : Table) :
    (weights w i p).length = p.length ∧ width (weights w i p) = width p := by
  induction p generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons a p ih =>
    rw [weights,List.length_cons,List.length_cons,width,width,len_scale,(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

lemma size_angular (i j : ℕ) :
    (angular i j).length+width (angular i j) ≤ 90 := by
  have h₁ (d : ℤ) (n : ℕ) (p : Z.Poly) :
      (unpack d n p).length=p.length ∧ width (unpack d n p) ≤ n := by
    have hd (a : ℤ) : (decode d n a).length=n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => rw [decode,List.length_cons,ih]
    induction p with
    | nil => exact ⟨rfl,Nat.zero_le _⟩
    | cons a p ih =>
      rw [unpack,List.length_cons,List.length_cons,ih.1,width,hd]
      exact ⟨rfl,max_le le_rfl ih.2⟩
  have h₂ (d : ℤ) (p : Table) : (pack d p).length=p.length := by
    induction p with
    | nil => rfl
    | cons a p ih => rw [pack,List.length_cons,List.length_cons,ih]
  have hc (p q : Table) : (times p q).length+width (times p q) ≤
      p.length+q.length+(width p+width q) := by
    unfold times
    exact add_le_add ((h₁ _ _ _).1.le.trans
      ((len_mul _ _).trans_eq (congrArg₂ (·+·) (h₂ _ p) (h₂ _ q)))) (h₁ _ _ _).2
  unfold angular result undo
  rw [(length_weights _ _ _).1,(length_weights _ _ _).2]
  refine (hc _ _).trans ?_
  have ha : width (swap coarse) ≤ 22 := by decide +kernel
  simp only [fac,(length_weights _ _ _).1,(length_weights _ _ _).2]
  have := shape
  omega

end Angular

end
end MaynardTaoAnalytic.Quartic

