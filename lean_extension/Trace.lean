module

public import Vertex

@[expose] public section

/-!
# Restriction and integration on the last coordinate

The pointwise continuous representative is used only for evaluating the face.
All comparisons with the spectrum use the project's Lebesgue L² operators.
-/
namespace XorOpenProblems.Face
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Gap MeasureTheory Set
open scoped Classical RealInnerProductSpace
noncomputable section

variable {n : ℕ}

def embedZero (n : ℕ) : C(↥(simplex n), ↥(simplex (n+1))) where
  toFun y := ⟨(Fin.last n).insertNth 0 y.1,
    (mem_simplex_insertNth _ _ _).mpr ⟨y.2,le_rfl,sub_nonneg.mpr y.2.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    intro j
    refine (Fin.last n).succAboveCases ?_ ?_ j
    · simpa only [Fin.insertNth_apply_same] using
        (continuous_const : Continuous (fun _ : simplex n => (0:ℝ)))
    · intro i
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply i).comp continuous_subtype_val

def section0 (f : CSimplex (n+1)) : CSimplex n := f.compContinuous (embedZero n)

def integrated (f : CSimplex (n+1)) : CSimplex n := section0 (A_C_op (Fin.last n) f)

lemma ext_section (f : CSimplex (n+1)) (y : Vec n) :
    extSimplex (section0 f) y = extSimplex f ((Fin.last n).insertNth 0 y) := by
  by_cases h : y ∈ simplex n
  · rw [extSimplex_of_mem _ h, extSimplex_of_mem _
        ((mem_simplex_insertNth _ _ _).mpr ⟨h, le_rfl, sub_nonneg.mpr h.2⟩)]
    rfl
  · rw [extSimplex_of_notMem _ h, extSimplex_of_notMem _ (fun q =>
          h ((mem_simplex_insertNth _ _ _).mp q).1)]

lemma ext_integrated (f : CSimplex (n+1)) :
    extSimplex (integrated f) = T_op (Fin.last n) (extSimplex f) := by
  funext y
  by_cases h : y ∈ simplex n
  · rw [extSimplex_of_mem _ h]
    change A_C_op (Fin.last n) f (embedZero n ⟨y,h⟩) = _
    rw [A_C_op_apply]
    change T_op (Fin.last n) (extSimplex f)
       (fun i => ((Fin.last n).insertNth (α := fun _ => ℝ) 0 y)
         ((Fin.last n).succAbove i)) = _
    simp only [Fin.insertNth_apply_succAbove]
  rw [extSimplex_of_notMem _ h]
  have hz : (fun t : ℝ => extSimplex f ((Fin.last n).insertNth t y)) = fun _ => 0 := by
    funext t
    exact extSimplex_of_notMem f (fun q => h ((mem_simplex_insertNth _ _ _).mp q).1)
  rw [T_op,onSimplex_extSimplex,hz]
  simp

lemma ext_ae (f : CSimplex n) :
    onSimplex n (toL2 f) =ᵐ[volume] extSimplex f := by
  have h := (ae_restrict_iff' (simplex_measurableSet n)).mp (toL2_ae_eq f)
  filter_upwards [h] with x hx
  by_cases h : x ∈ simplex n
  · exact (Set.indicator_of_mem h _).trans (hx h)
  · rw [onSimplex, Set.indicator_of_notMem h, extSimplex_of_notMem _ h]

lemma inner_ext (f g : CSimplex n) :
    ⟪toL2 f,toL2 g⟫ = ∫ x, extSimplex f x * extSimplex g x := by
  rw [L2Simplex.inner_eq_integral_onSimplex]
  exact integral_congr_ae ((ext_ae f).mul (ext_ae g))

lemma inner_integrated (f g : CSimplex (n+1)) :
    ⟪toL2 (integrated f), toL2 (integrated g)⟫ =
      ⟪A_op (Fin.last n) (toL2 f),toL2 g⟫ := by
  have he : ⟪A_op (Fin.last n) (toL2 f),toL2 g⟫ =
      ⟪toL2 f,A_op (Fin.last n) (toL2 g)⟫ := A_op_isSymmetric _ _ _
  rw [inner_ext,ext_integrated,ext_integrated,he,inner_A_op]
  exact integral_congr_ae (((T_congr _ (toL2_ae_eq f)).mul
      (T_congr _ (toL2_ae_eq g))).symm)

lemma inner_section (f : CSimplex (n+1)) :
    ⟪toL2 (section0 f), toL2 (integrated f)⟫ =
       ⟪toL2 (f.compContinuous (atZero (Fin.last n))),toL2 f⟫ := by
  let i := Fin.last n
  let z := f.compContinuous (atZero i)
  let W (x : Vec (n+1)) := extSimplex z x * extSimplex f x
  have hW : Integrable W volume := by
    have h : W = extSimplex (z*f) := by
      funext x
      by_cases hx : x ∈ simplex (n+1)
      · simp only [W,extSimplex_of_mem _ hx]
        rfl
      · simp [W,extSimplex_of_notMem _ hx]
    rw [h]
    exact extSimplex_integrable_vol _
  have hrow (y : Vec n) (t : ℝ) :
      W (i.insertNth t y) = extSimplex (section0 f) y * extSimplex f (i.insertNth t y) := by
    unfold W
    by_cases hm : i.insertNth t y ∈ simplex (n+1)
    · rw [extSimplex_of_mem z hm,ext_section]
      have hy := ((mem_simplex_insertNth _ _ _).mp hm).1
      rw [extSimplex_of_mem f ((mem_simplex_insertNth _ _ _).mpr
        ⟨hy,le_rfl,sub_nonneg.mpr hy.2⟩)]
      have he : atZero i ⟨i.insertNth t y,hm⟩ = embedZero n ⟨y,hy⟩ := by
        apply Subtype.ext
        change Function.update (i.insertNth (α := fun _ => ℝ) t y) i 0 = i.insertNth (α := fun _ => ℝ) 0 y
        ext j
        refine i.succAboveCases ?_ ?_ j
        · simp only [Function.update_self,Fin.insertNth_apply_same]
        · intro k
          rw [Function.update_of_ne (i.succAbove_ne k), Fin.insertNth_apply_succAbove,
            Fin.insertNth_apply_succAbove]
      exact congrArg (fun v => f v * extSimplex f (i.insertNth t y)) he
    · rw [extSimplex_of_notMem f hm, mul_zero, mul_zero]
  rw [inner_ext, inner_ext, ext_integrated]
  change _ = ∫ x,W x
  rw [slice_integral i hW,integral_integral_swap (slice_integrable i hW)]
  simp_rw [hrow, integral_const_mul]
  simp only [T_op, onSimplex_extSimplex, i]

lemma line_formula (i : Fin (n+1)) (f : CSimplex (n+1)) (x : simplex (n+1)) :
    A_C_op i f x = ∫ t : ℝ, extSimplex f (Function.update x.1 i t) := by
  rw [A_C_op_apply]
  unfold A_raw T_op
  rw [onSimplex_extSimplex]
  congr 1
  ext t
  congr 1
  ext j
  refine i.succAboveCases ?_ ?_ j
  · simp only [Function.update_self,Fin.insertNth_apply_same]
  · intro k
    rw [Function.update_of_ne (i.succAbove_ne k), Fin.insertNth_apply_succAbove]

lemma line_trace (f : CSimplex (n+2)) (i : Fin (n+1)) (y : simplex (n+1)) :
    A_C_op i.castSucc f (embedZero _ y) = A_C_op i (section0 f) y := by
  rw [line_formula, line_formula]
  simp_rw [ext_section, Fin.insertNth_update, Fin.succAbove_last_apply]
  rfl

lemma units_apply (f : CSimplex (n+1)) (x : simplex (n+1)) :
    A_u_C (units (n+1)) f x = ∑ i, A_C_op i f x := by
  simp only [A_u_C,units, sum_apply,one_smul]

theorem section_equation (f : CSimplex (n+2)) {lam : ℝ}
    (he : A_u (units (n+2)) (toL2 f) = lam • toL2 f) :
    lam • toL2 (section0 f) - A_u (units (n+1)) (toL2 (section0 f)) =
      toL2 (integrated f) := by
  have hc : A_u_C (units (n+2)) f = lam • f := by
    apply toL2_injective
    rw [toL2_A_u_C,he,map_smul]
  have hz : lam • section0 f - A_u_C (units (n+1)) (section0 f) = integrated f := by
    ext y
    have hh := DFunLike.congr_fun hc (embedZero _ y)
    rw [units_apply, Fin.sum_univ_castSucc] at hh
    simp_rw [line_trace] at hh
    change lam * f (embedZero _ y) - A_u_C (units (n+1)) (section0 f) y =
      A_C_op (Fin.last (n+1)) f (embedZero _ y)
    rw [units_apply,sub_eq_iff_eq_add']
    exact hh.symm
  rw [← toL2_A_u_C, ← map_smul, ← map_sub,hz]

end
end XorOpenProblems.Face

