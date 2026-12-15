module

@[expose] public section

namespace XorOpenProblems.PriceTable

structure Rule where
  col : Nat
  mass : Nat
  plus : Nat
  minus : Nat

def U : Nat := 100000000
def Q : Nat := 100000000000
def V : Nat := 10000000000

def digit (row col : Nat) : Nat := (row >>> (32*col)) % 4294967296

def pay (r : Rule) (x : Nat) : Nat :=
  let t := if x < U then r.minus else r.plus
  let d := U*V+t*x-t*U
  r.mass*(d+V*x-V*U)/d

def group (row j : Nat) : List Rule → Nat
  | [] => 0
  | r::rs => pay r (digit row (min (j+r.col) 400)) + group row j rs

def rows (j : Nat) : Nat → List Nat → List (List Rule) → Nat
  | 0,_,_ => 0
  | i+1,cs,ks => group (cs.headD 0) j (ks.headD []) + rows j i cs.tail ks.tail

def fee (h j : Nat) : Int :=
  let x := digit h j
  let pen := max (digit h (j-1)-x) (x-digit h (min 400 (j+1)))
  (4*(j:Int)*(x-(U:Int))+pen)*Q

structure Book where
  h : List Nat
  b : List Nat
  c : List Nat
  kernels : List (List Rule)
  ends : List (List Rule)
  lower : List Int

def rowCost (m : Book) (i j : Nat) :=
  rows j i (m.c.drop (400-i)) m.kernels + group (m.c[400]?.getD 0) j (m.ends[i]?.getD [])

def verify (m : Book) (i j : Nat) : Bool :=
  decide (fee (m.h[i]?.getD 0) j ≤ (320*(U:Int))*(m.lower[i]?.getD 0+rowCost m i j))

def many (m : Book) (i : Nat) : Nat → Bool
  | 0 => true
  | j+1 => verify m i j && many m i j

end XorOpenProblems.PriceTable
