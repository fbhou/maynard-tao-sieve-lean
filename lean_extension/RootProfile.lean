module

public import RootBalance

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Telescope the incoming cost and apply the square-root perturbation.
All operators still act on bounded, finite profiles. -/
open Finset
variable {R η t y A r ε : ℝ} {U : Profile}

lemma paid_telescope (hu : Sectors (η^2) R U) {n : ℕ} (hn : R < n*η^2) :
    (∑ j ∈ range n,paid (R+1) (U (j+1))) = ∑ j ∈ range n,paid (R+1) (U j) := by
  have hh := Finset.sum_range_sub (fun j => paid (R+1) (U j)) n
  rw [sum_sub_distrib,hu.off hn] at hh
  simpa [paid,spent,sub_eq_zero] using hh

theorem profile_balance (hu : Sectors (η^2) R U) (hs : size U = 1) (he : 0 < η)
    (p : Support t y A r) :
    let Y := tilted (η^2) R U
    score (η^2) R U+1-2*log y-A*r^2-η^2-2*t*η +
      A*(size Y-2*r*prod Y U+r^2) ≤ 2*t*flow (η^2) R U := by
  intro Y
  obtain ⟨m,hm⟩ := hu.limit
  have h := sum_le_sum (s:=range m) fun j _ => sector_balance hu he p j
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at h

  rw [paid_telescope hu hm,←hu.size_range hm,←hu.tilt.size_range hm,
    ←hu.prod_range hm (remove U),←hu.prod_range hm (remove (tilted (η^2) R U)),
    ←hu.tilt.prod_range hm U,←hu.tilt.prod_range hm (remove U),hs] at h
  unfold topPrice at h
  unfold Y score flow
  linarith only [h]

def loss (η R ε : ℝ) (U : Profile) :=
  debit η R U/ε+(prod U (remove U)+debit η R U)*ε*(R+η^2)

def face (c y A r : ℝ) := c+1-2*log y-A*r^2

theorem variance_test (hu : Sectors (η^2) R U) (hs : size U = 1)
    (he : 0 < η) (he' : η ≤ 1) (hx : 0 < ε) (hx' : ε^2*(R+η^2) ≤ 1)
    (p : Support t y A r) (hr : 0 ≤ r) :
    A*(face (score (η^2) R U) y A r-η^2-2*t*η-2*t*loss η R ε U) ≤ 4*t^2*spread U := by
  have h₁ := profile_balance hu hs he p
  have h₂ := vertex_variation hu hs he he' hx hx'
  dsimp only at h₁ h₂
  have h₃ := covariance hu hu.tilt hs p.tpos.le p.apos.le hr
  unfold loss face
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ p.apos.le,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg p.apos.le p.tpos.le)]

end
end XorOpenProblems.Ladder
