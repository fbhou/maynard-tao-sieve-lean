module

public import MaynardTaoAnalytic.ThreeCoordinates

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Variational closure in dimension four. All three mixed terms
are the same integral after a cyclic permutation. -/
open Set Relative Low Gap

variable {F : Vec 3 → ℝ}

def allLines (F : Vec 3 → ℝ) (p : Vec 3) :=
  interaction 0 F p+interaction 1 F p+interaction 2 F p

lemma rem_point (x y z : ℝ) : remLen (point x y z) = 1-x-y-z := by
  simp [remLen,Fin.sum_univ_succ,point];ring

lemma all_lines (h : Symmetric F) :
    triple (allLines F) = turns (lineGain (triple F)) := by
  have hh := triple_sym h
  funext x y z
  have h0 (t : ℝ) : Function.update (point x y z) 0 t=point t y z := by
    ext i;fin_cases i <;> simp [point,Function.update]
  have h1 (t : ℝ) : Function.update (point x y z) 1 t=point x t z := by
    ext i;fin_cases i <;> simp [point,Function.update]
  have h2 (t : ℝ) : Function.update (point x y z) 2 t=point x y t := by
    ext i;fin_cases i <;> simp [point,Function.update]
  change allLines F (point x y z) = _
  simp only [allLines,interaction,crossTerm,rem_point,h0,h1,h2,turns,lineGain,position,front,
    show 1-y-z-x=1-x-y-z by ring,show 1-z-x-y=1-x-y-z by ring]
  have hm (t : ℝ) : F (point x t z) = triple F t z x := hh.cycle x t z
  have hn (t : ℝ) : F (point x y t) = triple F t x y := (hh.cycle t x y).symm
  rw [hh.cycle z x y,← hh.cycle x y z]
  have hj : (∫ t in Icc 0 (1-x-y-z),F (point x t z)) =
      ∫ t in Icc 0 (1-x-y-z),triple F t z x :=
    setIntegral_congr_fun measurableSet_Icc fun t _ => hm t
  have he : (∫ t in Icc 0 (1-x-y-z),F (point x y t)) =
      ∫ t in Icc 0 (1-x-y-z),triple F t x y :=
    setIntegral_congr_fun measurableSet_Icc fun t _ => hn t
  rw [hj,he]
  rfl

lemma marginal_eq (h : Symmetric F) :
    marginalQ F=3*cone 1 (lineGain (triple F)) := by
  have hb := interaction_bdd h.toFit
  have hv : BFn (allLines F) := ((hb 0).add (hb 1)).add (hb 2)
  have hs (p : Vec 3) (hp : allLines F p ≠ 0) : p ∈ simplex 3 := by
    apply h.supp p
    intro hz
    simp [allLines,interaction,crossTerm,hz] at hp
  rw [marginalQ,Fin.sum_univ_three,cube_interaction h.toFit,cube_interaction h.toFit,
    cube_interaction h.toFit,← cube_add (hb 0) (hb 1),← cube_add ((hb 0).add (hb 1)) (hb 2)]
  change cube (allLines F)=_
  rw [simplex_three hv hs,all_lines h,cone_turns (f:=lineGain (triple F)) (gain_reg (triple_sym h).reg)]

theorem marginal_rank_four : Low.Rank 3 (Mk_val 3-1) := by
  intro F G hF hG
  obtain ⟨a,b,hne,h⟩ := rank_three_rows (triple_sym hF) (triple_sym hG)
  have hu := hF.mix hG a b
  let H := fun x => a*F x+b*G x
  change 0 ≤ deficit (triple H) (triple H) at h
  rw [deficit_value (F:=triple H) (triple_sym hu)] at h
  refine ⟨a,b,hne,?_⟩
  rw [marginal_eq hu,simplex_mass hu.toFit]
  exact sub_nonneg.mp h

end
end MaynardTaoAnalytic.Quartic

