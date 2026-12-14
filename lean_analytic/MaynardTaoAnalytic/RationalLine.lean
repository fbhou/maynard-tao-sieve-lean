module

public import MaynardTaoAnalytic.ArrayMoments
public import MaynardTaoAnalytic.CertificateData

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The rational line bound used off the principal family. -/
open Set Certificate Low
namespace Test

def psiNum : Z.Poly := [1000,-2689,994,7031,-11506,5191]
def psi : RP := RP.make psiNum 1000
def stretch : RP := RP.make [100,39] 100
def direction := psi*stretch
def massN : RP := RP.frac 588020379967 3150000000000
def sqD : RP := RP.make [40,7] 40
def charge : RP := RP.frac 4575 10000 * (RP.make [239,-39] 200)^4

def multiplier : RP :=
  RP.make [9216000000,8736000000,3112480000,523075000,41657350,1260525] 1

def dualVector : Family.Poly :=
  [RP.make [0,12390912000,19822051200,80825045480,-86381204182,902809347,18924961720,3901387840,213661560] 1,
   RP.make [0,0,-18321408000,-108151219200,164366730880,-21193242268,-46228082782,-8650030760,-427323120] 1,
   RP.make [0,0,0,-48598272000,-145727884800,26607186120,46257014538,8632692747,427323120] 1,
   RP.make [0,0,0,0,141385728000,47876044800,-6056897280,-2296484568,-130783842] 1,
   RP.make [0,0,0,0,0,-39866880000,-31976560000,-8800821400,-979282150,-37390773] 1]

lemma dir_mass_ok : ((direction^2).average-massN).zero = true := by decide +kernel
lemma multiplier_ok : (multiplier-1).nonneg 8 = true := by decide +kernel
lemma solve_ok : Family.equation sqD psi multiplier dualVector = true := by decide +kernel
lemma charge_ok : (multiplier*(1-charge)-Family.cost psi dualVector).nonneg 8 = true := by
  decide +kernel

end Test

def psi (t : ℝ) := Test.psi.ev t
def stretch (t : ℝ) := 1+39/100*t
def factor1 (t : ℝ) := psi t*stretch t
def N : ℝ := 588020379967/3150000000000
def budget (L : ℝ) := (4575/10000)*(1+39/200*(1-L))^4

lemma N_range : 186/1000 < N ∧ N < 187/1000 := by norm_num [N]
lemma N_pos : 0 < N := by linarith [N_range.1]

lemma psi_cont : Continuous psi := Test.psi.cont
lemma stretch_cont : Continuous stretch := by unfold stretch;fun_prop
lemma factor1_cont : Continuous factor1 := psi_cont.mul stretch_cont

lemma stretch_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ stretch t := by unfold stretch;linarith
lemma stretch_small {t : ℝ} (ht : t ≤ 1) : stretch t ≤ 14/10 := by unfold stretch;linarith

lemma psi_val (x : ℝ) : psi x = Z.val x Test.psiNum/1000 := by
  rw [psi,Test.psi,RP.make_val _ (by decide)];push_cast;rfl
lemma stretch_val (x : ℝ) : Test.stretch.ev x = stretch x := by
  rw [Test.stretch,RP.make_val _ (by decide)];norm_num [Z.val,stretch];ring
lemma massN_val (x : ℝ) : Test.massN.ev x = N := by
  rw [Test.massN,RP.ev_frac _ (by decide)];push_cast;rfl

lemma factor1_mass : (∫ t in Icc (0:ℝ) 1,factor1 t^2) = N := by
  have h := RP.equal Test.dir_mass_ok 0
  rw [RP.average_val,massN_val,total1] at h
  simp only [RP.ev_pow,Test.direction,RP.ev_mul,stretch_val] at h
  exact h

lemma budget_pos {L : ℝ} (h : L ∈ I) : 0 < budget L := by
  have hl := sub_nonneg.mpr h.2
  unfold budget;positivity

lemma charge_val (L : ℝ) : Test.charge.ev L = budget L := by
  rw [Test.charge,RP.ev_mul,RP.ev_frac _ (by decide),RP.ev_pow,RP.make_val _ (by decide)]
  norm_num [Z.val,budget];ring

lemma sqD_val (L : ℝ) : Test.sqD.ev L = 1+175/1000*L := by
  rw [Test.sqD,RP.make_val _ (by decide)]
  norm_num [Z.val];ring

theorem line_cost {f : Unary} {L : ℝ} (hf : Relative.BFn f) (hL : L ∈ I) :
    gain L f ≤ (lineTest L psi f)^2/budget L + (175/1000*L)*lineMoment L f := by
  have hd : 1/2 ≤ Test.sqD.ev L := by rw [sqD_val];linarith [hL.1]
  have hh := Family.covers (k:=8) (H:=Test.multiplier) (ψ:=Test.psi) (d:=Test.sqD)
    (G:=Test.dualVector) (m:=Test.charge)
    Test.multiplier_ok Test.solve_ok Test.charge_ok hL hd (budget_pos hL) (charge_val L).ge
  have hz := line_comparison hf hL.1 hh
  rw [sqD_val,add_sub_cancel_left] at hz
  exact hz

end
end MaynardTaoAnalytic.Quartic

