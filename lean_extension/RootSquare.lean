module

public import RootCharge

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

/-! The signed, weighted Cauchy inequality on a single fiber. -/
variable {j : ℕ} {a R t s η x : ℝ} {U : Profile} {X : Vec j}

lemma spare_row (a R x : ℝ) (X : Vec j) :
    spare a R ((Fin.last j).insertNth x X) = spare a R X-x := by
  rw [spare,spare,Fin.sum_insertNth];ring

lemma value_row (a : ℝ) (hx : 0 ≤ x) (hX : X ∈ scaledSimplex j R) :
    value a R ((Fin.last j).insertNth x X) = √(spare a R X-x) := by
  rw [value,spare_row,min_eq_left ((sub_le_self _ hx).trans (spare_range hX _).2)]

lemma hard_integral (hu : Sectors a R U) (X : Vec j) :
    (∫ x in Icc a (spare a R X),row (U (j+1)) x X) = marginal (U (j+1)) X := by
  symm
  apply zero_extend_int measurableSet_Icc
  intro x hx
  by_contra h
  have hb := hu.big (j+1) ((Fin.last j).insertNth x X) h
  have h₁ := ((hu.level (j+1)).supp ((Fin.last j).insertNth x X) h).2
  have h₂ := hb (Fin.last j)
  rw [Fin.sum_insertNth] at h₁
  rw [Fin.insertNth_apply_same] at h₂
  exact hx ⟨h₂,by unfold spare;linarith only [h₁,hu.cutoff]⟩

lemma sq_expansion (hx : 0 < x) (t s u v : ℝ) :
    2*u*v-2*t*(√s*u*v-u*(√(s-x)*v)) ≤
      x*v^2+u^2*dual s t x := by
  rw [dual,rise]
  apply (mul_le_mul_iff_left₀ hx).mp
  rw [add_mul,mul_assoc (u^2),div_mul_cancel₀ _ hx.ne']
  linarith only [sq_nonneg (x*v-u*(1-t*(√s-√(s-x))))]

lemma single_price (U : Profile) (a : ℝ) (hX : X ∈ scaledSimplex j R) (t : ℝ)
    (x : ℝ) (hx : 0 ≤ x) (hp : 0 < x) :
    let c := √(↑(j+1:ℕ):ℝ)
    let G := row (U (j+1)) x X
    let H := row (tilted a R U (j+1)) x X
    2*U j X*(c*G)-2*t*(tilted a R U j X*(c*G)-U j X*(c*H)) ≤
      (↑(j+1:ℕ):ℝ)*x*G^2+(U j X)^2*dual (spare a R X) t x := by
  intro c G H
  have hv : H = √(spare a R X-x)*G := by
    unfold H G row slice tilted
    rw [value_row _ hx hX]
  have hs := sq_expansion hp t (spare a R X) (U j X) (c*G)
  have hc : c^2 = (↑(j+1:ℕ):ℝ) := sq_sqrt (by positivity)
  rw [mul_pow,hc] at hs
  rw [hv,tilted,value_eq _ hX]
  linarith only [hs]

end
end XorOpenProblems.Ladder
