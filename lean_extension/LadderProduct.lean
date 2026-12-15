module

public import LadderFillTest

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

/-! The inserted product has mass one and the expected coordinate
cost is additive, including the sector without any soft positions. -/
variable {n k : ℕ} {a : ℝ} {φ : ℝ → ℝ}

structure Seed (a : ℝ) (φ : ℝ → ℝ) : Prop where
  good : BFn φ
  positive : ∀ t ∈ Ico 0 a,0 ≤ φ t
  norm : (∫ t in Ico 0 a,φ t^2) = 1

def mean (a : ℝ) (φ : ℝ → ℝ) := ∫ t in Ico 0 a,t*φ t^2

lemma mean_nn (a : ℝ) (φ : ℝ → ℝ) : 0 ≤ mean a φ :=
  setIntegral_nonneg measurableSet_Ico (fun _ ht => mul_nonneg ht.1 (sq_nonneg _))

lemma mult_join (φ : ℝ → ℝ) (t : ℝ) (Z : Vec k) :
    mult φ (Rates.join t Z) = φ t * mult φ Z := by
  rw [mult,Fin.prod_univ_succAbove _ 0]
  simp only [Rates.join,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mult]

lemma mult_sym (φ : ℝ → ℝ) (k : ℕ) : Sym (mult (k:=k) φ) := by
  intro Z σ
  exact Equiv.prod_comp σ (fun i => φ (Z i))

lemma mult_unit (hp : Seed a φ) (k : ℕ) :
    (∫ Z in soft k a,mult φ Z^2) = 1 := by
  induction k with
  | zero =>
    have h : soft 0 a = Set.pi Set.univ (fun _ : Fin 0 => Ico (0:ℝ) a) := by
      ext;simp [soft]
    have hv : volume (soft 0 a) = 1 := by rw [h,volume_pi_pi];simp
    have he : ∀ Z : Vec 0,mult φ Z^2 = 1 := by intro Z;simp [mult]
    simp_rw [he]
    rw [setIntegral_const,smul_eq_mul,Measure.real,hv]
    simp
  | succ k ih =>
    rw [soft_split (mult_bdd hp.good _).sq 0]
    change (∫ t in Ico 0 a,∫ Z in soft k a,mult φ (Rates.join t Z)^2) = 1
    simp_rw [mult_join,mul_pow,integral_const_mul,ih,mul_one]
    exact hp.norm

lemma mult_coordinate (ha : 0 ≤ a) (hp : Seed a φ) (i : Fin (k+1)) :
    (∫ y in soft (k+1) a,small a (y i)*mult φ y^2) = mean a φ := by
  have h := soft_charge (mult_bdd hp.good _) (mult_sym _ _) ha 0 i
  simp only [zero_add,mult_join,mul_pow,integral_const_mul,mult_unit hp,mul_one] at h
  exact h

lemma mult_paid (ha : 0 ≤ a) (hp : Seed a φ) (k : ℕ) :
    (∫ Z in soft k a,(∑ i,Z i)*mult φ Z^2) = k*mean a φ := by
  have he : (∫ Z in soft k a,(∑ i,Z i)*mult φ Z^2) =
      ∫ Z in soft k a,∑ i,small a (Z i)*mult φ Z^2 := by
    refine setIntegral_congr_fun (soft_meas _ _) ?_
    intro Z hz
    simp only [small,ite_eq_left (hz _),Finset.sum_mul]
  rw [he]
  have hi (i : Fin k) : IntegrableOn (fun Z : Vec k => small a (Z i)*mult φ Z^2) (soft k a) :=
    (((small_bdd ha).comp (u:=fun Z : Vec k => Z i) (measurable_pi_apply _)).mul
      (mult_bdd hp.good _).sq).int _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  cases k with
  | zero => simp
  | succ k =>
    simp only [mult_coordinate ha hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end XorOpenProblems.Ladder
