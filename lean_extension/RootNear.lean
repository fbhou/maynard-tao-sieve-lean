module

public import RootProfile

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

/-! Take the comparison profile from a dimension whose logarithm is
of order L². This makes the variational error small on the scale L. -/
variable {m n : ℕ} {L H h η R : ℝ} {U : Profile}

theorem remote (s : Scale n L h η) :
    ∃ (m : ℕ) (H R : ℝ) (U : Profile),n ≤ m ∧ H = log (m:ℕ) ∧ L ≤ H ∧ L^2 ≤ 2*H ∧ H ≤ L^2 ∧
      Witness m H h η R U := by
  let k := ⌊L⌋₊
  let m := n^k
  have hk₁ : 1 ≤ k := Nat.le_floor (by simpa using s.one)
  have hm : n ≤ m := by
    exact le_trans (pow_one n).symm.le (pow_le_pow_right₀ s.dim hk₁)
  have ht : log m = (k:ℝ)*L := by
    unfold m;rw [Nat.cast_pow,log_pow,←s.base]
  have h₀ : L ≤ log m := by
    rw [ht]
    exact le_mul_of_one_le_left s.pos.le (by exact_mod_cast hk₁)
  have h₁ : L^2 ≤ 2*log m := by
    have hk : L < (k:ℝ)+1 := Nat.lt_floor_add_one L
    have hb : 2 ≤ L := by linarith only [s.deep,s.large]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_right (show L ≤ 2*(k:ℝ) by linarith only [hk,hb]) s.pos.le]
  have h₂ : log m ≤ L^2 := by
    rw [ht,sq]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le s.pos.le) s.pos.le
  obtain ⟨R,U,hw⟩ := get_witness s hm rfl h₀ h₂
  exact ⟨m,log m,R,U,hm,rfl,h₀,h₁,h₂,hw⟩

lemma debit_bound (s : Scale n L h η) (w : Witness m H h η R U) (hm : n ≤ m)
    (hl : L ≤ H) (hx : L^2 ≤ 2*H) (hh : H ≤ L^2) :
    L^2*debit η R U ≤ 1000*h^2 := by
  have hp := s.pos.trans_le hl
  have hn := s.dim.trans_le hm
  have h₀ := mul_le_mul_of_nonneg_right w.cost hp.le
  have h₁ := mul_le_mul_of_nonneg_left (s.large.trans hl) (sq_nonneg h)
  have hz : H*(center m-score (η^2) R U) ≤ 500*h^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [w.sharp,h₀,h₁]
  have hm' := mul_le_mul_of_nonneg_left (center_bounds hn).1 hp.le
  have ha : 1 ≤ h := by linarith only [s.deep]
  have ht : η*H ≤ 1 := by
    refine le_trans ?_ (s.micro hl hh)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (s.one.trans hl) (by decide : (3:ℕ) ≠ 0))
      s.small.1.le
  have hd : H*debit η R U ≤ 500*h^2 := by
    unfold debit
    linarith only [hz,hm',ht,one_le_pow₀ ha (n:=2)]
  have hh' := debit_nn w.sectors w.unit s.small.1 s.small.2
  linarith only [mul_le_mul_of_nonneg_right hx hh',hd]

lemma cost_loss (s : Scale n L h η) (w : Witness m H h η R U)
    (hd : L^2*debit η R U ≤ 1000*h^2) :
    L*loss η R L⁻¹ U ≤ 6000*h^2 := by
  have hp := s.pos
  have hh : 1 ≤ h := by linarith only [s.deep]
  have hr := w.sectors.radius
  have hb : debit η R U ≤ 1 := by
    have h₀ := pow_le_pow_left₀ (by linarith only [hh] : 0 ≤ 1000*h) s.large 2
    apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
    linarith only [hd,h₀,sq_nonneg h]
  have he : prod U (remove U)+debit η R U ≤ 21*h :=
    by linarith only [w.amplitude,hb,hh]
  have hv : R+η^2 ≤ 201*h := by
    linarith only [w.rad,hh,pow_le_one₀ s.small.1.le s.small.2 (n:=2)]
  have hq := mul_le_mul he hv (by positivity) (by linarith only [hh])
  rw [loss,div_inv_eq_mul,mul_add,show L*((prod U (remove U)+debit η R U)*L⁻¹*(R+η^2)) =
      (prod U (remove U)+debit η R U)*(R+η^2) by field_simp]
  linarith only [hd,hq,sq_nonneg h]

lemma perturb_scale (s : Scale n L h η) (w : Witness m H h η R U) :
    (L⁻¹)^2*(R+η^2) ≤ 1 := by
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos s.pos _)]
  linarith only [w.rad,s.deep,s.large,pow_le_one₀ s.small.1.le s.small.2 (n:=2),
    pow_le_pow_right₀ s.one (by decide : 1 ≤ 2)]

end
end XorOpenProblems.Ladder
