module

public import RootLinear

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

/-! The observable √s on each finite sector. The radius is enlarged
by one cutoff so the logarithm is always evaluated on positive slack. -/
variable {n : ℕ} {a R ε : ℝ} {U : Profile}

def spare (a R : ℝ) (X : Vec n) := R+a-∑ i,X i
def value (a R : ℝ) (X : Vec n) := √(min (spare a R X) (R+a))
def tilted (a R : ℝ) (U : Profile) : Profile :=
  fun j X => value a R X*U j X

lemma spare_range {X : Vec n} (hx : X ∈ scaledSimplex n R) (a : ℝ) :
    a ≤ spare a R X ∧ spare a R X ≤ R+a := by
  unfold spare
  exact ⟨by linarith only [hx.2],sub_le_self _ (Finset.sum_nonneg fun i _ => hx.1 i)⟩

lemma value_bdd (a R : ℝ) (n : ℕ) : BFn (value (n:=n) a R) := by
  refine ⟨by unfold value spare;fun_prop,_,sqrt_nonneg (R+a),fun X => ?_⟩
  rw [value,abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt (min_le_right _ _)

lemma value_sq (X : Vec n) (a R : ℝ) (ha : 0 ≤ R+a) : value a R X^2 ≤ R+a := by
  have h : value a R X ≤ √(R+a) := sqrt_le_sqrt (min_le_right _ _)
  exact (pow_le_pow_left₀ (sqrt_nonneg _) h 2).trans_eq (sq_sqrt ha)

lemma value_eq {X : Vec n} (a : ℝ) (hx : X ∈ scaledSimplex n R) :
    value a R X = √(spare a R X) := by
  rw [value,min_eq_left (spare_range hx a).2]

lemma value_sym (a R : ℝ) : Sym (value (n:=n) a R) := by
  intro X σ
  simp only [value,spare,Function.comp_apply,Equiv.sum_comp σ X]

lemma Sectors.tilt (hu : Sectors a R U) : Sectors a R (tilted a R U) := by
  refine ⟨hu.cutoff,hu.radius,fun j => ?_,fun j X h => hu.big j X (right_ne_zero_of_mul h)⟩
  have hf := hu.level j
  refine ⟨⟨(value_bdd a R j).mul hf.toBFn,fun X h => hf.supp X (right_ne_zero_of_mul h)⟩,
    ?_,fun X => mul_nonneg (sqrt_nonneg _) (hf.pos X)⟩
  intro X σ
  simp only [tilted,value_sym a R X σ,hf.sym X σ]

lemma tilted_mass (hu : Sectors a R U) (hs : size U = 1) :
    size (tilted a R U) ≤ R+a := by
  obtain ⟨m,hm⟩ := hu.limit
  refine le_trans (b:=(R+a)*size U) ?_ (by rw [hs,mul_one])
  rw [hu.tilt.size_range hm,hu.size_range hm,Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [mass,mass,←integral_const_mul]
  refine integral_mono (hu.tilt.level j).toFit.square
    ((hu.level j).toFit.square.const_mul _) (fun X => ?_)
  rw [tilted,mul_pow]
  exact mul_le_mul_of_nonneg_right (value_sq X a R (add_pos hu.radius hu.cutoff).le)
    (sq_nonneg _)

lemma perturb (hu : Sectors a R U) (hh : ε^2*(R+a) ≤ 1) :
    Sectors a R (along (-ε) (tilted a R U) U) := by
  refine ⟨hu.cutoff,hu.radius,fun j => ?_,fun j X hx => hu.big j X ?_⟩
  · have hf := hu.level j
    have hg := hu.tilt.level j
    refine ⟨⟨((BFn.const _).mul hg.toBFn |>.add hf.toBFn),fun X h => hf.supp X ?_⟩,?_,?_⟩
    · exact fun h₀ => h (by simp [along,tilted,h₀])
    · intro X σ
      simp only [along,hg.sym X σ,hf.sym X σ]
    intro X
    have hc := mul_le_mul_of_nonneg_left
      (value_sq X a R (add_pos hu.radius hu.cutoff).le) (sq_nonneg ε)
    have h : ε*value a R X ≤ 1 := le_of_sq_le_sq (by rw [mul_pow,one_pow];exact hc.trans hh)
      zero_le_one
    rw [along,tilted]
    linarith only [mul_le_mul_of_nonneg_right h (hf.pos X)]
  exact fun h₀ => hx (by simp [along,tilted,h₀])

def flow (a R : ℝ) (U : Profile) :=
  prod (tilted a R U) (remove U) - prod U (remove (tilted a R U))

end
end XorOpenProblems.Ladder
