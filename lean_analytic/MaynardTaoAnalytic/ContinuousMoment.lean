module

public import MaynardTaoAnalytic.SecondMinMax

@[expose] public section

namespace MaynardTaoAnalytic.Enclosure
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Inner products and pointwise marginal equations for continuous
symmetric functions on the tetrahedron. -/
open Set Relative Quartic Low Gap

def OnSimplex3 (f : CSimplex 3) (F : Ternary) :=
  ∀ x y z,solid x y z → triple (extSimplex f) x y z = F x y z

variable {f g : CSimplex 3} {F G : Ternary}

lemma inner_on (hf : OnSimplex3 f F) (hg : OnSimplex3 g G) :
    ⟪toL2 f,toL2 g⟫ = prod3 F G := by
  let v := fun p => extSimplex f p*extSimplex g p
  have hb : BFn v := (ext_fit f).toBFn.mul (ext_fit g).toBFn
  have hp (p) (h : v p ≠ 0) : p ∈ simplex 3 :=
    (ext_fit f).supp p (fun he => h (by simp [v,he]))
  have hh : ⟪toL2 f,toL2 g⟫ = ∫ x,v x := by
    rw [L2.inner_def,← integral_indicator (simplex_measurableSet _)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp (toL2_ae_eq f),
      (ae_restrict_iff' (simplex_measurableSet _)).mp (toL2_ae_eq g)] with p ha hc
    by_cases h : p ∈ simplex 3
    · rw [indicator_of_mem h,Real.inner_apply,ha h,hc h]
    rw [indicator_of_notMem h]
    exact (not_ne_iff.mp (mt (hp p) h)).symm
  rw [hh,cube_ext (ext_fit f) v (by intro p hp;simp [v,hp]),simplex_three hb hp]
  exact cone_congr fun x y z hx hy hz h =>
    congrArg₂ (· * ·) (hf _ _ _ ⟨hx,hy,hz,h⟩) (hg _ _ _ ⟨hx,hy,hz,h⟩)

lemma norm_on (hf : OnSimplex3 f F) : ‖toL2 f‖^2 = square3 F := by
  rw [← real_inner_self_eq_norm_sq,inner_on hf hf,prod3_self]

lemma symmetric_ext (hf : OnSimplex3 f F) (h : S3 F) : Symmetric (extSimplex f) := by
  refine ⟨ext_fit f,fun p σ => ?_⟩
  by_cases hp : p ∈ simplex 3
  · have hs (p : Vec 3) (hp : p ∈ simplex 3) :
        extSimplex f p = F (p 0) (p 1) (p 2) := by
      have hv := hf _ _ _ (solid_of_mem hp)
      rwa [triple,point_full] at hv
    rw [hs _ ((simplex_perm_mem _ _).mpr hp),hs _ hp]
    have e := σ.injective
    have h₁ : σ 0 ≠ σ 1 := e.ne (by decide)
    have h₂ : σ 0 ≠ σ 2 := e.ne (by decide)
    have h₃ : σ 1 ≠ σ 2 := e.ne (by decide)
    simp only [Function.comp_apply]
    generalize σ 0 = a,σ 1 = b,σ 2 = c at *
    fin_cases a <;> fin_cases b <;> fin_cases c <;> first
      | contradiction
      | rfl
      | exact h.flip _ _ _
      | exact h.tail _ _ _
      | exact h.cycle _ _ _
      | exact (h.cycle _ _ _).symm
      | exact h.back _ _ _
  rw [extSimplex_of_notMem _ hp,extSimplex_of_notMem _ (mt (simplex_perm_mem _ _).mp hp)]

lemma image_on (hf : OnSimplex3 f F) (h : S3 F) :
    OnSimplex3 (A_u_C (units 3) f) (opThree F) := by
  intro x y z ht
  have h₁ := symmetric_ext hf h
  have hr {x y} (hs : tri x y) :
      lastRow (triple (extSimplex f)) x y = lastRow F x y :=
    setIntegral_congr_fun measurableSet_Icc fun a ha => hf x y a (hs.third ha)
  rw [triple,extSimplex_of_mem _ ((point_mem _ _ _).mpr ht)]
  simp only [A_u_C,units,sum_apply,one_smul,A_C_op_apply,← h₁.toFit.trial.raw]
  exact (lines_three h₁ x y z).trans (by rw [opThree,hr ht.xy,hr ht.xz,hr ht.yz];rfl)

lemma residual_on (hf : OnSimplex3 f F) (hg : OnSimplex3 g G) (d : ℝ) :
    OnSimplex3 (g-d • f) (G-multiple d F) := by
  intro x y z ht
  have h₁ := hf x y z ht
  have h₂ := hg x y z ht
  rw [triple,extSimplex_of_mem _ ((point_mem _ _ _).mpr ht)] at h₁ h₂ ⊢
  change g ⟨_,_⟩ - d*f ⟨_,_⟩ = G x y z-d*F x y z
  rw [h₁,h₂]

end
end MaynardTaoAnalytic.Enclosure

