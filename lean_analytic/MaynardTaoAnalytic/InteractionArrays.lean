module

public import MaynardTaoAnalytic.InteractionData

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The array calculations for the interaction kernel. The indices
of the two mixed moments refer to powers of the triangular slack. -/
open Certificate Grid

namespace Interaction

def sizeD := (80:ℕ).factorial
def squareD : ℕ := 1000000000000000000000000000000

def stripMoment (j k : ℕ) (p : Table) :=
  massArray (80-(j+k+2)) 0 j k p
def column (j k : ℕ) (p : Table) : Z.Poly :=
  Z.add (0::stripMoment j k p) (Z.scale (-1) (stripMoment (j+1) k p))

def wedgeRows (k : ℕ) (p : Table) (j : ℕ) : Table → Table
  | [] => []
  | a::v => add (sep a (column j k p)) (wedgeRows k p (j+1) v)

def piece (k : ℕ) := Bi.mkD (wedgeRows k coarse 0 coarse) (sizeD*squareD)

def cTerm (i j : ℕ) : ℤ :=
  digits * (↑(i.factorial*j.factorial*(sizeD/(i+j+3).factorial) +
    ((i+1).factorial*(j+1).factorial+6*(i+j).factorial)*
      (sizeD/(i+j+4).factorial) : ℕ) : ℤ)
def dTerm (i j : ℕ) : ℤ :=
  -guess * (↑(2*(i+j).factorial*(sizeD/(i+j+3).factorial) : ℕ) : ℤ)

def linkRow (i j : ℕ) (a : Z.Poly) : Table → Table
  | [] => []
  | b::q =>
    let ab := sep a b
    add (Grid.scale (dTerm i j) ab)
      (slack (add (Grid.scale (cTerm i j) ab) (linkRow i (j+1) a q)))

def links (q : Table) (i : ℕ) : Table → Table
  | [] => []
  | a::p => add (linkRow i 0 a q) (slack (links q (i+1) p))

def bilinear :=
  Bi.mkD (links coarse 0 coarse) (sizeD*squareD*1000000000000000)

def radialSq (k : ℕ) :=
  (radial (94-(k+2)) 0 0 k Test.sqArray).divide squareD
def base (k : ℕ) := (Bi.row (radialSq k)).swap.turn
def joined := base 2+(Bi.X+Bi.Y)*base 1+Bi.sep RP.X RP.X*base 0

def mixed := Witness.piece1.turn + Bi.Y*Witness.piece0.turn
def combined := joined + 2*(mixed+mixed.swap+Witness.bilinearData.strip.strip.strip)

end Interaction

end
end MaynardTaoAnalytic.Quartic

