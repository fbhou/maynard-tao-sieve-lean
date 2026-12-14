module

public import MaynardTaoAnalytic.BernsteinRadius
public import MaynardTaoAnalytic.SectionMass

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Rational upper envelope for the sum of the squared errors. -/
open Certificate Grid Set Finset
namespace Section

def envelope : ℕ → RP
  | 0 => 0
  | j+1 => envelope j + RP.integer ((↑((22:ℕ).choose j):ℤ)*level j) *
      RP.X^j * (1-RP.X)^(22-j)

def guard : RP := RP.make
  [625000000,0,-26062747110,128106529457,-314359893865,485682085025,-288612516055,
    -1361422849419,7428756722139,-26472537948258,83839928497902,-243795704891778,
    622850731928386,-1329793121620730,2285222553145402,-3058870925536248,
    3046109440123972,-2032301468489444,556478691248944,510455319617014,
    -768689406288956,506431675436689,-197089179733059,43935686331297,-4364199243495]
  1000000000000

def diffPoly := RP.frac 1 1600 * (1-RP.X) -
  RP.X^2 * Test.dR * (envelope 23).divide 1000000000

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

lemma guard_eq : (diffPoly - (1-RP.X)*guard).zero = true := by decide +kernel
lemma guard_pos : guard.nonneg 6 = true := by decide +kernel

lemma envelope_val (x : ℝ) (k : ℕ) :
    (envelope k).ev x = ∑ j ∈ range k,bern 22 x j * level j := by
  induction k with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope,RP.ev_add,ih,RP.ev_mul,RP.ev_mul,RP.ev_int,
      RP.ev_pow,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X,Finset.sum_range_succ,bern]
    push_cast;ring

theorem envelope_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)^2 * density t *
      (∑ j ∈ range 23,bern 22 (1-t) j*((level j:ℝ)/1000000000)) ≤ (25/1000)^2*t := by
  have hr : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hh : 0 ≤ diffPoly.ev (1-t) := by
    rw [RP.equal guard_eq,RP.ev_mul,RP.ev_sub,RP.ev_one,RP.ev_X]
    exact mul_nonneg (sub_nonneg.mpr hr.2) (RP.eval_nonneg guard_pos hr)
  rw [diffPoly,RP.ev_sub,RP.ev_mul,RP.ev_frac _ (by decide),RP.ev_sub,RP.ev_one,RP.ev_X,
    RP.ev_mul,RP.ev_mul,RP.ev_pow,RP.ev_X,Test.dR_val,RP.ev_divide _ (by decide),envelope_val] at hh
  push_cast at hh
  simp_rw [← mul_div_assoc,← sum_div]
  linarith only [hh]

end Section

end
end MaynardTaoAnalytic.Quartic

