module

public import LapBasis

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

/-! Laplace integration of the mass and the radius term in one
sector. The variable s after translation is the unused radius. -/
variable {n : ℕ} {a z : ℝ}

lemma fall_add (z x t : ℝ) : fall z (x+t) = fall z x*fall z t := by
  rw [fall,fall,fall,mul_add,neg_add,exp_add]

lemma density_id (a z : ℝ) (X : Vec n) :
    fall z (feature 1 X)*base a X^2 = density a z X := by
  have he : fall z (feature 1 X) = ∏ i,fall z (X i) := by
    simp only [fall,feature,pow_one,Finset.mul_sum,←Finset.sum_neg_distrib,Real.exp_sum]
  rw [he,base,density,div_pow,Real.sq_sqrt (by positivity),←mul_div_assoc,
    ← Finset.prod_pow,← Finset.prod_mul_distrib]
  rfl

def massTerm (a : ℝ) (i j : Key) (n : ℕ) (R : ℝ) :=
  dot (mono (n:=n) a i R) (mono a j R)

lemma mass_at (a z : ℝ) (i j : Key) (s : ℝ) (X : Vec n) :
    fall z (s+feature 1 X) *
        (mono a i (s+feature 1 X) X * mono a j (s+feature 1 X) X) =
    (fall z s*positivePower (i.1+j.1) s)*vol a z (i.2+j.2) X := by
  rw [fall_add,mono,mono,add_sub_cancel_right,vol,←density_id,←power_mul,pow_add]
  ring

def massVal (z a : ℝ) (i j : Key) (n : ℕ) :=
  moment z (i.1+j.1)*bucket a z (i.2+j.2) n

def radiusVal (z a : ℝ) (i j : Key) (n : ℕ) :=
  moment z (i.1+j.1+1)*bucket a z (i.2+j.2) n +
  moment z (i.1+j.1)*cost a z (i.2+j.2) n

lemma mass_eval (ha : 0 < a) (hz : 0 < z) (i j : Key) (n : ℕ) :
    Evaluates (fun R => fall z R*massTerm a i j n R) (massVal z a i j n) := by
  have h : Evaluates (fun p : ℝ × Vec n => fall z p.1 *
      (mono a i p.1 p.2 * mono a j p.1 p.2)) (massVal z a i j n) := by
    apply Evaluates.shear (S:=feature 1) (by fun_prop)
    refine ((power_eval hz (i.1+j.1)).tensor (bucket_eval ha hz (i.2+j.2) n)).congr ?_ rfl
    exact fun p => (mass_at a z i j p.1 p.2).symm
  refine h.integrate.congr ?_ rfl
  intro x; simp only [massTerm,dot,integral_const_mul]

lemma next_power (x : ℝ) (i : ℕ) :
    positivePower (i+1) x = x*positivePower i x := by
  rcases lt_or_ge 0 x with h|h
  · rw [power_at h,power_at h,pow_succ,mul_comm]
  simp [power_off h]

lemma radius_eval (ha : 0 < a) (hz : 0 < z) (i j : Key) (n : ℕ) :
    Evaluates (fun R => R*(fall z R*massTerm a i j n R)) (radiusVal z a i j n) := by
  have h : Evaluates (fun p : ℝ × Vec n => p.1 * (fall z p.1 *
      (mono a i p.1 p.2 * mono a j p.1 p.2))) (radiusVal z a i j n) := by
    apply Evaluates.shear (S:=feature 1) (by fun_prop)
    have h₀ := (power_eval hz (i.1+j.1+1)).tensor (bucket_eval ha hz (i.2+j.2) n)
    have h₁ := (power_eval hz (i.1+j.1)).tensor (cost_eval ha hz (i.2+j.2) n)
    refine (h₀.add h₁).congr ?_ rfl
    intro p
    rw [mass_at,next_power]
    ring
  refine h.integrate.congr ?_ rfl
  intro x; simp only [massTerm,dot,integral_const_mul]

end
end XorOpenProblems.Laplace
