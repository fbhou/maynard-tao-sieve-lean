module

public import MeshRaw

@[expose] public section
namespace XorOpenProblems.PriceTable
noncomputable section

/-! A piece of a translated tent on a rational subinterval. Coordinates
of the subinterval use scale D. Its two moment numerators have the
common positive denominator 420 D^7. -/

def D : Nat := 1000000000000
def common : Nat := 420*D^7

structure Tile where
  lo : Nat
  hi : Nat
  sl : Bool
  pl : Bool

structure Parcel where
  lo : Nat
  hi : Nat
  tiles : List Tile

def constS (k : Nat) (sl : Bool) : Int := if sl then 1-(k:Int) else k+1
def signS (sl : Bool) : Int := if sl then 100 else -100
def constP (l : Nat) (pl : Bool) : Int :=
  if pl then 1-(l:Int) else if l=400 then 1 else l+1
def signP (l : Nat) (pl : Bool) : Int :=
  if pl then 80 else if l=400 then 0 else -80

def primitive0 (a b c d : Int) (x : Nat) : Int :=
  2*(420*a*c*x*(D:Int)^6 + 140*b*c*(x:Int)^3*(D:Int)^4 +
    105*a*d*(x:Int)^4*(D:Int)^3 + 70*b*d*(x:Int)^6*D)
def primitive1 (a b c d : Int) (x : Nat) : Int :=
  2*(210*a*c*(x:Int)^2*(D:Int)^5 + 105*b*c*(x:Int)^4*(D:Int)^3 +
    84*a*d*(x:Int)^5*(D:Int)^2 + 60*b*d*(x:Int)^7)

def Tile.mom (s : Tile) (k l : Nat) (f : Int → Int → Int → Int → Nat → Int) : Int :=
  let u := f (constS k s.sl) (signS s.sl) (constP l s.pl) (signP l s.pl)
  u s.hi - u s.lo

def mass0 (k l : Nat) : List Tile → Int
  | [] => 0
  | s::ss => s.mom k l primitive0 + mass0 k l ss
def mass1 (k l : Nat) : List Tile → Int
  | [] => 0
  | s::ss => s.mom k l primitive1 + mass1 k l ss

def sGood (k : Nat) (s : Tile) : Bool :=
  if s.sl then decide (k*D^2 ≤ 100*s.lo^2+D^2 ∧ 100*s.hi^2 ≤ k*D^2)
  else decide (k*D^2 ≤ 100*s.lo^2 ∧ 100*s.hi^2 ≤ (k+1)*D^2)
def pGood (l : Nat) (s : Tile) : Bool :=
  if s.pl then decide (l*D^3 ≤ 80*s.lo^3+D^3 ∧ 80*s.hi^3 ≤ l*D^3)
  else decide (l*D^3 ≤ 80*s.lo^3 ∧ (l=400 ∨ 80*s.hi^3 ≤ (l+1)*D^3))

def inSpan (k l cap lo hi : Nat) (s : Tile) : Bool :=
  decide (s.lo < s.hi ∧ lo*D ≤ s.lo*V ∧ s.hi*V ≤ hi*D ∧ 100*s.hi^2 ≤ cap*D^2)
    && sGood k s && pGood l s

def ordered (k l cap lo hi : Nat) : Nat → List Tile → Bool
  | _,[] => true
  | last,s::ss => decide (last ≤ s.lo) && inSpan k l cap lo hi s &&
      ordered k l cap lo hi s.hi ss

def ruleCheck (k cap : Nat) (r : Rule) (p : Parcel) : Bool :=
  let x := mass0 k r.col p.tiles
  let y := mass1 k r.col p.tiles
  decide (r.col ≤ 400 ∧ p.lo ≤ r.plus ∧ r.plus ≤ r.minus ∧ r.minus ≤ p.hi ∧ p.hi ≤ 2*V) &&
  decide ((p.hi-r.plus)*(r.plus-p.lo) ≤
    (r.minus-r.plus)*(3*V+r.plus-p.hi-p.lo)) &&
  decide ((r.mass:Int)*common ≤ x*Q ∧ y*V ≤ x*r.plus) &&
  ordered k r.col cap p.lo p.hi 0 p.tiles

def packCheck (k cap : Nat) : Nat → List Rule → List Parcel → Bool
  | _,[],[] => true
  | d,r::rs,p::ps => decide (d ≤ r.col) && ruleCheck k cap r p &&
      packCheck k cap (r.col+1) rs ps
  | _,_,_ => false

def fullSet (i : Nat) := book.kernels[i]?.getD []
def lastSet (i : Nat) := book.ends[i]?.getD []

def rowChecks (full last : List (List Parcel)) (i : Nat) : Bool :=
  packCheck i (i+1) 0 (fullSet i) (full[i]?.getD []) &&
  packCheck i i 0 (lastSet i) (last[i]?.getD [])

end
end XorOpenProblems.PriceTable
