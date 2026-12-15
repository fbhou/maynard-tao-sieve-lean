module

public import LadderScale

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

/-! The large-radius exclusion, followed by the sharp comparison
at the operative radius. -/
variable {R h H η p v d T : ℝ}

structure Data (R h H η p v d T : ℝ) : Prop where
  rad : 0 < R
  deep : 120 ≤ h
  big : 1000*h ≤ H
  eps : 0 < η
  tiny : η*H^3 ≤ 1
  low : H-1 ≤ T
  high : T ≤ H+1
  price : T+H-h+1-R ≤ 2*d
  margin : 2*d ≤ T+H-h+1-R+3*η
  positive : 0 ≤ d
  coupling : 0 ≤ p
  cs : 0 ≤ v
  cost : p^2+v ≤ 2*h*R
  main : (1-2*η)*T^2 ≤ (d+p)^2+v

lemma Data.one (s : Data R h H η p v d T) : 1 ≤ H := by linarith only [s.deep,s.big]
lemma Data.height (s : Data R h H η p v d T) : 0 < H := zero_lt_one.trans_le s.one
lemma Data.top (s : Data R h H η p v d T) : 0 < T :=
  by linarith only [s.low,s.big,s.deep]

lemma Data.micro (s : Data R h H η p v d T) {k : ℕ} (hk : k ≤ 3) :
    η*H^k ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.one hk) s.eps.le).trans s.tiny

lemma Data.loss (s : Data R h H η p v d T) : 2*η*T ≤ 4 := by
  have h₁ := s.micro (by decide : 1 ≤ 3)
  have h₀ := s.micro (by decide : 0 ≤ 3)
  rw [pow_one] at h₁
  rw [pow_zero,mul_one] at h₀
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left s.high s.eps.le]

lemma Data.radius (s : Data R h H η p v d T) : R ≤ 200*h := by
  let q := R/8+4*h
  have hq : 0 ≤ q := by unfold q;linarith only [s.rad,s.deep]
  have hq' : p^2+v ≤ q^2 := by
    unfold q
    linarith only [s.cost,sq_nonneg (R/8-4*h)]
  have hp : p ≤ q := le_of_sq_le_sq (by linarith only [hq',s.cs]) hq
  have hh : (1-2*η)*T^2 ≤ (d+q)^2 := by
    linarith only [s.main,hq',mul_le_mul_of_nonneg_left hp s.positive]
  have ht : T ≤ d+q+4 := by
    rcases le_total T (d+q) with h|h
    · linarith only [h]
    apply (mul_le_mul_iff_right₀ s.top).mp
    linarith only [hh,mul_le_mul_of_nonneg_left h (add_nonneg s.positive hq),
      mul_le_mul_of_nonneg_right s.loss s.top.le]
  have h₀ := s.micro (by decide : 0 ≤ 3)
  rw [pow_zero,mul_one] at h₀
  unfold q at ht
  linarith only [ht,s.low,s.deep,s.margin,h₀]

lemma Data.costs (s : Data R h H η p v d T) : v ≤ 400*h^2 ∧ p ≤ 20*h := by
  have hd : 0 ≤ h := by linarith only [s.deep]
  have hx : p^2+v ≤ 400*h^2 := by
    linarith only [s.cost,mul_le_mul_of_nonneg_left s.radius hd]
  exact ⟨by linarith only [hx,sq_nonneg p],le_of_sq_le_sq
    (by linarith only [hx,s.cs]) (by positivity)⟩

lemma Data.error (s : Data R h H η p v d T) :
    H*(2*η*T^2) ≤ 8 ∧ 2*η*T^2 ≤ 8 := by
  have h₁ : T^2 ≤ (2*H)^2 := pow_le_pow_left₀ s.top.le (by linarith only [s.high,s.one]) _
  have h₂ : H*(2*η*T^2) ≤ 8 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg s.height.le s.eps.le),s.tiny]
  exact ⟨h₂,(le_mul_of_one_le_left (by have := s.eps;positivity) s.one).trans h₂⟩

lemma Data.rough (s : Data R h H η p v d T) : H*(T-d-p) ≤ 408*h^2 := by
  rcases le_total (T-d-p) 0 with hz|hz
  · exact (mul_nonpos_of_nonneg_of_nonpos s.height.le hz).trans (by positivity)
  have hl : H ≤ 2*(d+p) :=
    by linarith only [s.price,s.low,s.radius,s.coupling,s.big,s.deep]
  linarith only [s.main,sq_nonneg (T-d-p),mul_le_mul_of_nonneg_right hl hz,s.error.2,
    s.costs.1,one_le_pow₀ (show 1 ≤ h by linarith only [s.deep]) (n:=2)]

lemma Data.sharp (s : Data R h H η p v d T) :
    H*(H*(T-H-(1-h+2*p-R))-v) ≤ 100000*h^3 := by
  have hl : H-110*h ≤ d+p := by linarith only [s.price,s.low,s.radius,s.coupling,s.deep]
  have ho : 1 ≤ h^3 := one_le_pow₀ (by linarith only [s.deep])
  have h₁ : H^2*(2*(T-d-p)) ≤ H*v+90000*h^3 := by
    rcases le_total (T-d-p) 0 with he|he
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg H) he,
        mul_nonneg s.height.le s.cs,ho]
    have hx := mul_le_mul_of_nonneg_left s.rough (show 0 ≤ h by linarith only [s.deep])
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl he) s.height.le
    linarith only [hx,hh,mul_le_mul_of_nonneg_right s.main s.height.le,s.error.1,ho,
      mul_nonneg s.height.le (sq_nonneg (T-d-p))]
  linarith only [h₁,mul_le_mul_of_nonneg_right s.margin (sq_nonneg H),ho,
    s.micro (by decide : 2 ≤ 3)]

end
end XorOpenProblems.Ladder
