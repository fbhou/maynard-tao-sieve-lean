module

public import MaynardTaoAnalytic.MarginalRank

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! On the upper corner of the unit square, x, y and 2-x-y
are exchangeable. This yields both quadratic bounds without a
diagonalization of the averaging kernel. -/
open Set Relative
variable {F G : ℝ × ℝ → ℝ} {c : ℝ}

abbrev I := Icc (0:ℝ) 1
abbrev uni : Measure ℝ := volume.restrict I

def corner (F : ℝ × ℝ → ℝ) :=
  ∫ x in I, ∫ y in Icc (1-x) 1,F (x,y)

def onCorner (F : ℝ × ℝ → ℝ) := {p : ℝ × ℝ | 1-p.1 ≤ p.2}.indicator F

lemma corner_bdd (hF : BFn F) : BFn (onCorner F) :=
  hF.cut (measurableSet_le (measurable_const.sub measurable_fst) measurable_snd)

lemma corner_cube {F : ℝ × ℝ → ℝ} (hF : BFn F) :
    corner F = ∫ p,onCorner F p ∂uni.prod uni := by
  rw [integral_prod _ ((corner_bdd hF).int _)]
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  have he : (fun y => onCorner F (x,y)) = (Ici (1-x)).indicator (fun y => F (x,y)) := by
    ext y;by_cases h : 1-x ≤ y <;> simp only [onCorner,indicator,mem_ofPred_eq,mem_Ici,h,↓reduceIte]
  have hs : I ∩ Ici (1-x) = Icc (1-x) 1 := by
    ext y;simp only [I,mem_inter_iff,mem_Icc,mem_Ici]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    exact fun h => ⟨⟨by linarith [hx.2,h.1],h.2⟩,h.1⟩
  rw [he,uni,setIntegral_indicator measurableSet_Ici,hs]

lemma corner_mono (hF : BFn F) (hG : BFn G) (he : ∀ x y,F (x,y) ≤ G (x,y)) :
    corner F ≤ corner G := by
  rw [corner_cube hF,corner_cube hG]
  apply integral_mono ((corner_bdd hF).int _) ((corner_bdd hG).int _)
  intro p
  by_cases hp : 1-p.1 ≤ p.2
  · simp only [onCorner,indicator,mem_ofPred_eq,hp,↓reduceIte];exact he p.1 p.2
  simp only [onCorner,indicator,mem_ofPred_eq,hp,↓reduceIte,le_refl]

lemma corner_add (hF : BFn F) (hG : BFn G) :
    corner (fun p => F p+G p) = corner F + corner G := by
  rw [corner_cube (hF.add hG),corner_cube hF,corner_cube hG,
    ← integral_add ((corner_bdd hF).int _) ((corner_bdd hG).int _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : 1-p.1 ≤ p.2 <;> simp only [onCorner,indicator,mem_ofPred_eq,hp,↓reduceIte,add_zero]

lemma corner_scale (c : ℝ) (F : ℝ × ℝ → ℝ) :
    corner (fun p => c*F p) = c*corner F := by
  simp only [corner,integral_const_mul]

lemma corner_sym (hF : BFn F) : corner (fun p => F (p.2,p.1)) = corner F := by
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) (uni.prod uni) (uni.prod uni) :=
    Measure.measurePreserving_swap
  rw [corner_cube (hF.comp (u:=fun p : ℝ × ℝ => (p.2,p.1)) measurable_swap),corner_cube hF,← hmp.integral_comp' (g:=onCorner F)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  rcases p with ⟨x,y⟩
  have he : 1-x ≤ y ↔ 1-y ≤ x := by constructor <;> intro <;> linarith
  change onCorner (fun p => F (p.2,p.1)) (x,y) = onCorner F (y,x)
  simp only [onCorner,indicator,mem_ofPred_eq,he]

lemma corner_reflect (F : ℝ × ℝ → ℝ) :
    corner (fun p => F (p.1,2-p.1-p.2)) = corner F := by
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  have h := intervalIntegral.integral_comp_sub_left (fun y => F (x,y)) (2-x)
    (a:=1-x) (b:=1)
  rw [show 2-x-1 = 1-x by ring,show 2-x-(1-x) = 1 by ring,
    intervalIntegral.integral_of_le (by linarith [hx.1] : 1-x ≤ 1),
    intervalIntegral.integral_of_le (by linarith [hx.1] : 1-x ≤ 1)] at h
  simpa only [← integral_Icc_eq_integral_Ioc] using h

lemma corner_diag (f : ℝ → ℝ) :
    corner (fun p => f p.1) = ∫ x in I,x*f x := by
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  change (∫ _y in Icc (1-x) 1,f x) = _
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_sub_cancel,
    ENNReal.toReal_ofReal hx.1]

end
end MaynardTaoAnalytic.Low

