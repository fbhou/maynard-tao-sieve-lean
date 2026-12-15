module

public import LadderProduct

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

/-! Undo the cell decomposition after inserting a product of mass one. -/
variable {j k n : ℕ} {a R : ℝ} {U : Profile} {φ : ℝ → ℝ}
open Finset

lemma choose_nn {j n : ℕ} (hj : j ≤ n) : 0 < (n.choose j:ℝ) := by
  exact_mod_cast Nat.choose_pos hj

lemma parts_fill (hu : Sectors a R U) (hp : Seed a φ) (hj : j ≤ n) : 
    parts a (fill n a φ U) j = U j := by
  ext X
  by_cases hx : X ∈ hard j a
  · let e := layout (Nat.add_sub_of_le hj)
    rw [parts_eq (fill_sym hu _ _) e hx]
    have hh : (∫ Z in soft (n-j) a,fill n a φ U (pack e X Z)^2) =
        (U j X/√(n.choose j:ℝ))^2 := by
      have h : (∫ Z in soft (n-j) a,fill n a φ U (pack e X Z)^2) =
          ∫ Z in soft (n-j) a,(U j X/√(n.choose j:ℝ))^2*mult φ Z^2 := by
        refine setIntegral_congr_fun (soft_meas _ _) (fun Z hz => ?_)
        rw [fill_pack hu e hx hz,mul_pow]
      rw [h,integral_const_mul,mult_unit hp,mul_one]
    rw [hh,Real.sqrt_sq (div_nonneg ((hu.level j).pos X) (sqrt_nonneg _)),
      mul_div_cancel₀ _ (sqrt_pos.mpr (choose_nn hj)).ne']
  rw [not_ne_iff.mp (mt parts_big hx),not_ne_iff.mp (mt (hu.big j X) hx)]

lemma mass_fill (hu : Sectors a R U) (hp : Seed a φ) (hn : R < (↑(n+1:ℕ):ℝ)*a) :
    mass (fill n a φ U) = size U := by
  rw [parts_range (fill_test hu hp.good hp.positive _) a,hu.size_range hn]
  exact sum_congr rfl fun j hj => by rw [parts_fill hu hp (Nat.le_of_lt_succ (mem_range.mp hj))]

lemma sym_spent {F : Vec n → ℝ} (hf : Sym F) (a : ℝ) :
    Sym (fun x => spent a x * F x ^ 2) := by
  intro x σ
  simp only [spent_sym a x σ,hf x σ]

lemma charged_fill (hu : Sectors a R U) (hp : Seed a φ) (hj : j ≤ n) (X : Vec j) :
    averaged a (fun x => spent a x * fill n a φ U x ^ 2) j X =
      ((↑(n-j:ℕ):ℝ)*mean a φ/(n.choose j:ℝ)) * (U j X)^2 := by
  let e := layout (Nat.add_sub_of_le hj)
  rw [averaged_eq (sym_spent (fill_sym hu _ _) a) e]
  by_cases hx : X ∈ hard j a
  · rw [indicator_of_mem hx]
    have h : (∫ Z in soft (n-j) a,spent a (pack e X Z)*fill n a φ U (pack e X Z)^2) =
        ∫ Z in soft (n-j) a,(U j X/√(n.choose j:ℝ))^2*((∑ i,Z i)*mult φ Z^2) := by
      refine setIntegral_congr_fun (soft_meas _ _) (fun Z hz => ?_)
      rw [fill_pack hu e hx hz,spent_pack e hx hz]
      ring
    rw [h,integral_const_mul,mult_paid hu.cutoff.le hp,div_pow,sq_sqrt (by positivity)]
    ring
  rw [indicator_of_notMem hx,not_ne_iff.mp (mt (hu.big j X) hx)]
  ring

lemma paid_fill (hu : Sectors a R U) (hp : Seed a φ) (n : ℕ) :
    paid a (fill n a φ U) ≤ (n*mean a φ)*size U := by
  have hf := fill_test hu hp.good hp.positive n
  unfold paid
  rw [divide (sym_spent hf.sym a) (paid_integrable hf.toFit hu.cutoff.le)
    (fun x hx => (hf.supp x (by intro h; simp [h] at hx)).1) a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (size_partial hu (n+1))
    (mul_nonneg (Nat.cast_nonneg _) (mean_nn _ _)))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j hj
  have hl := Nat.le_of_lt_succ (mem_range.mp hj)
  have hv := choose_nn hl
  simp_rw [charged_fill hu hp hl]
  rw [integral_const_mul,←mul_assoc,mul_div_cancel₀ _ hv.ne']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n j)) (mean_nn _ _)) (mass_pos _)

end
end XorOpenProblems.Ladder
