module

public import LapRoot
public import LapPolys

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer forms after multiplication by the twelfth power of the
numerator of the rate. The integer entries include every sign. -/

def denPoly (n : ℕ) : ℤ :=
  (3353571788176)*4^1*(n:ℤ)^11 +
  (24008024697448)*4^2*(n:ℤ)^10 +
  (37494368269906)*4^3*(n:ℤ)^9 +
  (-452035773692936)*4^4*(n:ℤ)^8 +
  (1924740314686860)*4^5*(n:ℤ)^7 +
  (-6059554386362832)*4^6*(n:ℤ)^6 +
  (15341967199132632)*4^7*(n:ℤ)^5 +
  (-31348507552736256)*4^8*(n:ℤ)^4 +
  (49483520035346160)*4^9*(n:ℤ)^3 +
  (-53408438958468960)*4^10*(n:ℤ)^2 +
  (29012409226080000)*4^11*(n:ℤ)^1

def numPoly (n : ℕ) : ℤ :=
  (20768380251784)*4^2*(n:ℤ)^10 +
  (-34111102436210)*4^3*(n:ℤ)^9 +
  (-595348777401922)*4^4*(n:ℤ)^8 +
  (4126680026820338)*4^5*(n:ℤ)^7 +
  (-17275869848450076)*4^6*(n:ℤ)^6 +
  (55989774813133308)*4^7*(n:ℤ)^5 +
  (-147658460515263576)*4^8*(n:ℤ)^4 +
  (315192506549904504)*4^9*(n:ℤ)^3 +
  (-516387036034125312)*4^10*(n:ℤ)^2 +
  (573341585498380800)*4^11*(n:ℤ)^1 +
  (-319136501486880000)*4^12*(n:ℤ)^0

lemma den_eval {n : ℕ} (hn : 0 < n) :
    (denPoly n:ℝ) = (n:ℝ)^12*gramPoly (node n) := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold denPoly gramPoly node
  push_cast
  field_simp
  ring

lemma num_eval {n : ℕ} (hn : 0 < n) :
    (numPoly n:ℝ) = (n:ℝ)^12*sumPoly (node n) := by
  have hp : 0 < (n:ℝ) := by positivity
  unfold numPoly sumPoly node
  push_cast
  field_simp
  ring

def value (n L : ℕ) : ℤ :=
  denPoly n * (687584*10^104-(L:ℤ))+numPoly n*base10

def low (n Z L : ℕ) (c : ℤ) : ℤ :=
  (c*(Z:ℤ)*value n L - |c| * (|value n L| + ((Z:ℤ)+1)*|denPoly n| *pad))/
    (n:ℤ)^12

lemma directed {C E Z Y G l L P : ℝ}
    (he : 0 ≤ E) (hz : Z ≤ E) (he' : E ≤ Z+1)
    (hl : L ≤ l) (hl' : l ≤ L+P) :
    C*Z*Y-|C| * (|Y|+(Z+1)*|G| *P) ≤ C*E*(Y-G*(l-L)) := by
  have h₁ : |Z-E| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |l-L| ≤ P := by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith only [hl']
  have h₃ : |(Z-E)*Y| ≤ |Y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h₁
  have h₄ : |E*G*(l-L)| ≤ (Z+1)*|G| * P := by
    rw [abs_mul,abs_mul,abs_of_nonneg he]
    exact mul_le_mul (mul_le_mul_of_nonneg_right he' (abs_nonneg _))
      h₂ (abs_nonneg _) (mul_nonneg (he.trans he') (abs_nonneg _))
  have h₅ := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add h₃ h₄)) (abs_nonneg C)
  rw [←abs_mul] at h₅
  have h₆ := (le_abs_self _).trans h₅
  linarith only [h₆]

end
end XorOpenProblems.Laplace
