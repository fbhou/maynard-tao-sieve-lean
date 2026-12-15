module

public import LadderDivide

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

/-! Hard profiles have finitely many nonzero sectors. Their common
radius will be much smaller than the radius of a finite ground state. -/

abbrev Profile := (j : ℕ) → Vec j → ℝ

structure Sectors (a R : ℝ) (U : Profile) : Prop where
  cutoff : 0 < a
  radius : 0 < R
  level : ∀ j,Test R (U j)
  big : ∀ j X,U j X ≠ 0 → X ∈ hard j a

def size (U : Profile) := ∑' j,mass (U j)
def prod (U V : Profile) := ∑' j,dot (U j) (V j)
def remove (U : Profile) : Profile := fun j X => √(↑(j+1:ℕ):ℝ)*marginal (U (j+1)) X
def along (d : ℝ) (U V : Profile) : Profile := fun j X => d*U j X+V j X
def stretch (d : ℝ) (U : Profile) : Profile := fun j X => d*U j X

variable {j n : ℕ} {a R d : ℝ} {U V : Profile}
open Finset

lemma Sectors.count (hu : Sectors a R U) {X : Vec j} (hx : U j X ≠ 0) :
    (j:ℝ)*a ≤ R := by
  have h := sum_le_sum (s:=univ) (fun i _ => hu.big j X hx i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans ((hu.level _).supp _ hx).2

lemma Sectors.off (hu : Sectors a R U) (hj : R < j*a) : U j = fun _ => 0 := by
  ext X
  exact not_ne_iff.mp (fun hx => hj.not_ge (hu.count hx))

lemma Sectors.upper (hu : Sectors a R U) (hn : R < n*a) (j : ℕ) (hj : j ∉ range n) :
    U j = fun _ => 0 := by
  have hi := Nat.le_of_not_lt (mt mem_range.mpr hj)
  exact hu.off (hn.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hu.cutoff.le))

lemma Sectors.size_range (hu : Sectors a R U) (hn : R < n*a) :
    size U = ∑ j ∈ range n,mass (U j) := by
  refine tsum_eq_sum fun j hj => ?_
  simp [hu.upper hn j hj,mass]

lemma Sectors.prod_range (hu : Sectors a R U) (hn : R < n*a) (V : Profile) :
    prod U V = ∑ j ∈ range n,dot (U j) (V j) := by
  refine tsum_eq_sum fun j hj => ?_
  simp [hu.upper hn j hj,dot]

lemma size_nn (U : Profile) : 0 ≤ size U := tsum_nonneg fun _ => mass_pos _

lemma Sectors.limit (hu : Sectors a R U) : ∃ n : ℕ,R < n*a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R/a)
  exact ⟨n,(div_lt_iff₀ hu.cutoff).mp hn⟩

lemma Sectors.del (hu : Sectors a R U) : Sectors a R (remove U) := by
  refine ⟨hu.cutoff,hu.radius,fun j => (hu.level (j+1)).marg.scale (sqrt_nonneg _),?_⟩
  intro j X hx
  by_contra hh
  apply hx
  rw [remove]
  have he : marginal (U (j+1)) X = 0 := by
    unfold marginal
    apply integral_eq_zero_of_ae
    filter_upwards with t
    rw [row_join (hu.level _).sym]
    exact not_ne_iff.mp (fun h => hh (hard_join.mp (hu.big _ _ h)).2)
  rw [he,mul_zero]

lemma Sectors.add (hu : Sectors a R U) (hv : Sectors a R V) (hd : 0 ≤ d) :
    Sectors a R (along d U V) := by
  have h j := (hu.level j).scale hd
  refine ⟨hu.cutoff,hu.radius,fun j => ?_,?_⟩
  · have k := hv.level j
    refine ⟨⟨(h j).toBFn.add k.toBFn,fun X hx => ?_⟩,fun X σ => ?_,
      fun X => add_nonneg ((h j).pos X) (k.pos X)⟩
    · by_cases h0 : d*U j X = 0
      · exact k.supp X (by simpa only [along,h0,zero_add] using hx)
      exact (h j).supp X h0
    rw [along,along,(hu.level _).sym X σ,k.sym X σ]
  intro j X hx
  by_cases h0 : U j X = 0
  · exact hv.big j X (by simpa only [along,h0,mul_zero,zero_add] using hx)
  exact hu.big _ _ h0

lemma Sectors.mul (hu : Sectors a R U) (hd : 0 ≤ d) : Sectors a R (stretch d U) :=
  ⟨hu.cutoff,hu.radius,fun j => (hu.level j).scale hd,
    fun _ _ h => hu.big _ _ (right_ne_zero_of_mul h)⟩

lemma size_stretch (d : ℝ) (U : Profile) : size (stretch d U) = d^2 * size U := by
  rw [size,size,←tsum_mul_left]
  exact tsum_congr fun j => mass_scale d (U j)

lemma remove_stretch (d : ℝ) (U : Profile) : remove (stretch d U) = stretch d (remove U) := by
  ext j X
  simp only [remove,stretch,marginal,row,slice,integral_const_mul]
  ring

lemma prod_stretch (d : ℝ) (U V : Profile) : prod (stretch d U) (stretch d V) = d^2*prod U V := by
  simp only [prod,stretch,dot,← tsum_mul_left,← integral_const_mul]
  apply tsum_congr
  intro j
  apply integral_congr_ae
  filter_upwards with X
  ring

end
end XorOpenProblems.Ladder
