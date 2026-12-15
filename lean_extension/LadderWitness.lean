module

public import LadderArithmetic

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

/-! Every large dimension admits a unit hard profile with these
finite inequalities. No selection of a limiting optimizer is made. -/
variable {n m : ℕ} {L H h η R : ℝ} {U : Profile}

structure Witness (m : ℕ) (H h η R : ℝ) (U : Profile) : Prop where
  sectors : Sectors (η^2) R U
  unit : size U = 1
  rad : R ≤ 200*h
  cost : spread U ≤ 400*h^2
  amplitude : prod U (remove U) ≤ 20*h
  sharp : H*(H*(center m-score (η^2) R U)-spread U) ≤ 100000*h^3

lemma get_witness (s : Scale n L h η) (hm : n ≤ m) (he : H = log m)
    (hl : L ≤ H) (hh : H ≤ L^2) :
    ∃ R U,Witness m H h η R U := by
  have hn := s.dim.trans_le hm
  have hp : 0 < (m:ℝ) := by positivity
  have ht₀ : H-1 ≤ Mk_val m := he.symm ▸ lower_norm m hn
  have ht₁ : Mk_val m ≤ H+1 := he.symm ▸ universal_top hn
  obtain ⟨hη,hη'⟩ := s.small
  have hq : η^2 ≤ 1 := pow_le_one₀ hη.le hη'
  have hk : 1 ≤ Mk_val m := by linarith only [ht₀,hl,s.deep,s.large]
  obtain ⟨R,U,hu,hs,hr,hmain⟩ := pick_profile rfl hn (zero_lt_one.trans_le hk)
    hη hη' (hq.trans hk)

  have hv := price_range hp hu.cutoff
  have hd : Data R h H η (prod U (remove U)) (spread U)
      (softPrice (η^2) (m:ℝ)⁻¹ (Mk_val m+2*η-R)) (Mk_val m) := by
    refine ⟨hu.radius,s.deep,s.large.trans hl,hη,s.micro hl hh,ht₀,ht₁,?_,?_,?_,
      prod_nn hu hu.del,spread_nn hu hs,?_,hmain⟩
    · unfold softPrice
      linarith only [hv.1,he,s.linking,hη]
    · unfold softPrice
      linarith only [hv.2,he,s.linking,s.tiny hm]
    · unfold softPrice
      linarith only [price_nn hu.cutoff.le (inv_pos.mpr hp),hr]
    unfold spread
    have hx := s.logR hu.radius (by linarith only [hr,ht₁,hh,hη'])
    have hc := remove_estimate hu hs (by linarith only [s.deep] : 0 ≤ 2*h) hx
    linarith only [hc]
  refine ⟨R,U,hu,hs,hd.radius,hd.costs.1,hd.costs.2,?_⟩
  unfold center score
  rw [s.linking,←he]
  exact hd.sharp

lemma low_variance (s : Scale n L h η) (w : Witness m H h η R U) :
    spread U ≤ Mk_val n*(center n-score (η^2) R U+7*η) :=
  return_unit w.sectors w.unit (s.reserve w.sectors.radius w.rad)

lemma variance_lower (s : Scale n L h η) (w : Witness m H h η R U) :
    L*(spread U-L*(center n-score (η^2) R U+7*η)) ≤ 400*h^2 := by
  let x := center n-score (η^2) R U+7*η
  have he : 0 ≤ x := by
    unfold x
    linarith only [(center_bounds s.dim).1,pressure_unit w.sectors s.small.1 s.small.2 w.unit]
  have hm : Mk_val n ≤ L+1 := by rw [s.base];exact universal_top s.dim
  have hv : spread U ≤ (L+1)*x := (low_variance s w).trans (mul_le_mul_of_nonneg_right hm he)
  change L*(spread U-L*x) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr s.one),w.cost,he]

lemma variance_upper (s : Scale n L h η) (w : Witness m H h η R U) (hl : L ≤ H) :
    L*(H*(center m-score (η^2) R U)-spread U) ≤ 100000*h^3 := by
  rcases le_total (H*(center m-score (η^2) R U)-spread U) 0 with hv|hv
  · have hp : 0 ≤ h := by linarith only [s.deep]
    exact (mul_nonpos_of_nonneg_of_nonpos s.pos.le hv).trans (by positivity)
  exact (mul_le_mul_of_nonneg_right hl hv).trans w.sharp

theorem compare (s : Scale n L h η) (hm : n ≤ m) (he : H = log m)
    (hl : L ≤ H) (hh : H ≤ L^2) :
    L*(excess m-excess n) ≤ 101000*h^3 := by
  obtain ⟨R,U,w⟩ := get_witness s hm he hl hh
  have ho := pressure_unit w.sectors s.small.1 s.small.2 w.unit
  have hx := mul_le_mul_of_nonneg_left ho (mul_nonneg s.pos.le (sub_nonneg.mpr hl))
  have hp : 1 ≤ h := by linarith only [s.deep]
  have h₁ : η*(L*H) ≤ 1 := by
    refine le_trans ?_ (s.micro hl hh)
    have h₂ := s.one.trans hl
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hl
      (zero_le_one.trans h₂)).trans (le_trans (sq _).symm.le
      (pow_le_pow_right₀ h₂ (by decide : 2 ≤ 3)))) s.small.1.le
  rw [excess,excess,←he,←s.base]
  linarith only [variance_upper s w hl,variance_lower s w,hx,h₁,one_le_pow₀ hp (n:=3),
    pow_le_pow_right₀ hp (by decide : 2 ≤ 3)]

end
end XorOpenProblems.Ladder
