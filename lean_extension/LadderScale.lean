module

public import LadderUpper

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

/-! Uniform arithmetic for two dimension scales. The same cutoff
works for every comparison log n ≤ log m ≤ (log n)². -/
variable {n m : ℕ} {L H h η R : ℝ}

def width (L : ℝ) := (L^6)⁻¹
def depth (L : ℝ) := 12*log L

structure Scale (n : ℕ) (L h η : ℝ) : Prop where
  dim : 0 < n
  base : L = log n
  amount : h = depth L
  value : η = width L
  deep : 120 ≤ h
  large : 1000*h ≤ L
  many : L^22 ≤ n

lemma scale_eventually :
    ∀ᶠ n : ℕ in atTop, Scale n (log n) (depth (log n)) (width (log n)) := by
  have h₂ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have ht := (Real.tendsto_log_atTop.comp logs_top)
  filter_upwards [eventually_gt_atTop 0,power_small 22,logs_top.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop 12000),
    (h₂.comp ht).eventually (gt_mem_nhds zero_lt_one)] with n hn hm hl hh he
  change 12000 ≤ log (log n) at hh
  change log (log n)^2*exp (-log (log n)) < 1 at he
  change 0 < log n at hl
  rw [exp_neg,exp_log hl,←div_eq_mul_inv,div_lt_one hl] at he
  exact ⟨hn,rfl,rfl,rfl,by unfold depth; linarith only [hh],
    by unfold depth;nlinarith only [hh,he],hm⟩

lemma Scale.one (s : Scale n L h η) : 1 ≤ L := by linarith only [s.deep,s.large]
lemma Scale.pos (s : Scale n L h η) : 0 < L := zero_lt_one.trans_le s.one
lemma Scale.logLarge (s : Scale n L h η) : 10 ≤ log L := by
  have hv := s.deep
  rw [s.amount,depth] at hv
  linarith only [hv]

lemma Scale.small (s : Scale n L h η) : 0 < η ∧ η ≤ 1 := by
  rw [s.value,width]
  exact ⟨inv_pos.mpr (pow_pos s.pos _),inv_le_one_of_one_le₀ (one_le_pow₀ s.one)⟩

lemma Scale.linking (s : Scale n L h η) : log (η^2) = -h := by
  rw [s.value,s.amount,width,depth,log_pow,log_inv,log_pow]
  norm_num
  ring

lemma Scale.equality (s : Scale n L h η) : η*L^6 = 1 := by
  rw [s.value,width,inv_mul_cancel₀ (pow_pos s.pos _).ne']

lemma Scale.product (s : Scale n L h η) : L^4 ≤ n*η^2*η := by
  have hl := s.pos
  rw [s.value,width]
  field_simp
  exact s.many

lemma Scale.reserve (s : Scale n L h η) (hr : 0 < R) (hr' : R ≤ 200*h) :
    Room n R (η^2) η := by
  refine ⟨by exact_mod_cast s.dim,hr,s.small.1,s.small.2,rfl,?_,?_⟩
  · rw [s.linking,←s.base]
    linarith only [s.deep,s.large,s.small.2]
  rw [←s.base]
  have he : (R+2)*(L+2) ≤ L*L := by nlinarith only [hr',s.deep,s.large,hr]
  exact he.trans (le_trans (sq L).symm.le
    ((pow_le_pow_right₀ s.one (by decide : 2 ≤ 4)).trans s.product))

lemma Scale.tiny (s : Scale n L h η) (hn : n ≤ m) :
    (m:ℝ)⁻¹/η^2 ≤ η := by
  have hp := s.small.1
  have hm : 0 < (m:ℝ) := by exact_mod_cast s.dim.trans_le hn
  have hx : 1 ≤ m*η^2*η :=
    (one_le_pow₀ s.one).trans (s.product.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
        (sq_nonneg η)) hp.le))
  field_simp
  linarith only [hx]

lemma Scale.micro (s : Scale n L h η) (h₀ : L ≤ H) (h₁ : H ≤ L^2) :
    η*H^3 ≤ 1 := by
  have hx := pow_le_pow_left₀ (s.pos.le.trans h₀) h₁ 3
  rw [←pow_mul] at hx
  exact (mul_le_mul_of_nonneg_left hx s.small.1.le).trans_eq s.equality

lemma Scale.logR (s : Scale n L h η) (hr : 0 < R) (hr' : R ≤ L^2+3) :
    log R-log (η^2)+1 ≤ 2*h := by
  have ht : L^2+3 ≤ L^3 := by
    have hl : 3 ≤ L := by linarith only [s.deep,s.large]
    nlinarith only [hl,mul_le_mul_of_nonneg_right hl (sq_nonneg L)]
  have hl := Real.log_le_log hr (hr'.trans ht)
  rw [log_pow] at hl
  rw [s.linking,s.amount,depth]
  norm_num at hl
  linarith only [hl,s.logLarge]

end
end XorOpenProblems.Ladder
