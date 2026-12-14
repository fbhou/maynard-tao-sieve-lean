module

public import MaynardTaoAnalytic.MassCertificate

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Positive Bernstein averaging in the radius. The coefficients
below are scaled by 22!, so converting each homogeneous part is exact. -/
open Certificate
namespace Grid

def cutWeight (n j i : ℕ) : ℤ := ↑(i.factorial*(n-i).factorial*j.choose i)
def layer (n j k : ℕ) : Table → Table
  | [] => []
  | a::p => adjust (fun i => cutWeight n j (i+k)) 0 a::layer n j (k+1) p

def lowRow (n k : ℕ) : Z.Poly → Bool
  | [] => true
  | a::p => (decide (k ≤ n) || decide (a=0)) && lowRow n (k+1) p

def lowDeg (n k : ℕ) : Table → Bool
  | [] => true
  | a::p => lowRow n k a && lowDeg n (k+1) p

lemma layer_len (n j k : ℕ) (p : Table) : (layer n j k p).length = p.length := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih => rw [layer,List.length_cons,List.length_cons,ih]

lemma slack_len (p : Table) : (slack p).length = p.length+1 := by
  have h₁ (a : ℤ) (v : Table) : (Grid.scale a v).length = v.length := by
    induction v <;> simp_all [Grid.scale]
  have h₂ (q r : Table) : (add q r).length = max q.length r.length := by
    induction q generalizing r with
    | nil => simp [add]
    | cons a q ih =>
      cases r with
      | nil => simp [add]
      | cons c r => rw [add,List.length_cons,List.length_cons,List.length_cons,ih];omega
  have h₃ : (shiftX p).length = p.length := by induction p <;> simp_all [shiftX]
  simp only [slack,shear,h₂,h₁,h₃,List.length_cons];omega

end Grid
namespace Section
open Grid

def part (j : ℕ) (p : Table) := layer 22 j 0 p
def errorArray (p : Table) := slack (defect p)
def diff (j : ℕ) := add (errorArray (part j coarse)) (Grid.scale (-1) (part j (errorArray coarse)))
def constant : ℤ := digits^2*(Grid.denom (slack coarse))*↑((22:ℕ).factorial)
def numerator (j : ℕ) := times (diff j) (diff j)

def level : ℕ → ℤ
  | 0 => 160881155
  | 1 => 97084802
  | 2 => 62177015
  | 3 => 40780310
  | 4 => 27263199
  | 5 => 18388048
  | 6 => 12519782
  | 7 => 8560651
  | 8 => 5884915
  | 9 => 4081207
  | 10 => 2843209
  | 11 => 2020009
  | 12 => 1453232
  | 13 => 1074929
  | 14 => 812453
  | 15 => 627330
  | 16 => 487997
  | 17 => 375074
  | 18 => 275724
  | 19 => 184034
  | 20 => 99957
  | 21 => 31685
  | _ => 0

def check (j : ℕ) :=
  let p := numerator j
  decide (p.length+width p ≤ 105) &&
    decide (1000000000*encode 1 (massArray 104 0 0 0 p) ≤
      level j * (massDen 104 0 0 0:ℤ) * constant^2)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

lemma degree_pass : lowDeg 22 0 coarse = true ∧ lowDeg 22 0 (errorArray coarse) = true := by
  decide +kernel

end Section

end
end MaynardTaoAnalytic.Quartic

