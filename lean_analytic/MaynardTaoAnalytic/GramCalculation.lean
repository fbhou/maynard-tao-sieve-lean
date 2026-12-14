module

public import MaynardTaoAnalytic.GramEntries
public import MaynardTaoAnalytic.KernelCenter

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The Gram table contains pairings of five functions. We organize
them by three coordinate powers and two powers of the slack. The
first coordinate of Bi is always the larger of the two parameters. -/
open Set Finset Certificate Angular

namespace Gram

def reflected : Z.Poly → Z.Poly
  | [] => []
  | a::p =>
    let v := reflected p
    Z.add (a::Z.scale (-1) v) v

def reverse (p : RP) : RP := ⟨reflected p.num,p.pred⟩

structure Family where
  a : ℕ → RP
  b : ℕ → RP

def zeroP := RP.make [0] 1000
def oneP := RP.make [1000] 1000
def gPoly : ℕ → RP
  | 0 => RP.make [4454,-3882,22788,-24380] 1000
  | 1 => RP.make [18420,-12512,-289296,294400] 1000
  | _ => RP.make [19950,-420468,1174896,-789360] 1000

def g (i : ℕ) := RP.X*(1-RP.X)^2*gPoly i

def lead : Family := ⟨fun i => match i with
  | 0 => RP.make [0,-1000] 1000
  | 1 => oneP
  | _ => zeroP,fun i => if i=0 then oneP else zeroP⟩

def remove : Family :=
  ⟨fun i => if i=1 then Witness.W else zeroP,
   fun i => if i=0 then Witness.W+g 0 else g i⟩

def radius (b : Bool) (x : ℝ) := if b then 1-x else 1
def shift (b : Bool) : RP := if b then RP.X else 0
def atRadius (b : Bool) (p : RP) := if b then reverse p else p.atOne

def part (b : Bool) (p q : Family) (i j : ℕ) : Bi :=
  let M := fun k => atRadius b (entry i j k)
  let W := shift b*M 0+M 1
  let V := shift b^2*M 0 + 2*shift b*M 1 + M 2
  Bi.sep (M 0*p.a i+W*p.b i) (q.a j) +
    Bi.sep (W*p.a i+V*p.b i) (q.b j)

def accumulate (f : ℕ → Bi) : ℕ → Bi
  | 0 => 0
  | k+1 => accumulate f k + f k

def form (b : Bool) (p q : Family) :=
  accumulate (fun i => accumulate (part b p q i) 3) 3

def gram := form true lead lead-form true lead remove-(form true lead remove).swap+
  form false remove remove

end Gram

end
end MaynardTaoAnalytic.Quartic

