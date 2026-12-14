module

public import MaynardTaoAnalytic.SlackControl
public import MaynardTaoAnalytic.BlockCompressionMain

@[expose] public section

/-! Coordinate multiplication on the simplex and its interaction with
fiber integration. All identities hold on the ambient L² space. -/
namespace MaynardTaoAnalytic
open Real Set Filter MeasureTheory Finset
open scoped Classical RealInnerProductSpace
noncomputable section

variable {k n : ℕ}

lemma axis_memLp (i : Fin k) (a : ℝ → ℝ) (ha : Measurable a)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |a t| ≤ 1) (f : L2Simplex k) :
    MemLp (fun x => a (x i) * f x) 2 (μSimplex k) := by
  refine (Lp.memLp f).mono ((ha.comp (measurable_pi_apply i)).aestronglyMeasurable.mul
    (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet k)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb _ (simplex_subset_unitCube k hx i trivial))

def mulAxis (i : Fin k) (a : ℝ → ℝ) (ha : Measurable a)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |a t| ≤ 1) : L2Simplex k →ₗ[ℝ] L2Simplex k :=
  let G (f : L2Simplex k) : L2Simplex k := (axis_memLp i a ha hb f).toLp _
  let h (f : L2Simplex k) : (G f : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k]
      fun x => a (x i) * f x := MemLp.coeFn_toLp (axis_memLp i a ha hb f)
  { toFun := G
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [h (f+g), h f, h g, Lp.coeFn_add f g, Lp.coeFn_add (G f) (G g)]
        with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, mul_add]
    map_smul' := fun c f => by
      apply Lp.ext
      filter_upwards [h (c • f), h f, Lp.coeFn_smul c f, Lp.coeFn_smul c (G f)]
        with x h₁ h₂ h₃ h₄
      simp only [RingHom.id_apply,h₁,h₄,h₃,Pi.smul_apply,smul_eq_mul,h₂,mul_left_comm] }

def axis (i : Fin k) : L2Simplex k →ₗ[ℝ] L2Simplex k :=
  mulAxis i id measurable_id fun _ h => (abs_of_nonneg h.1).le.trans h.2

def rootAxis (i : Fin k) : L2Simplex k →ₗ[ℝ] L2Simplex k :=
  mulAxis i Real.sqrt Real.continuous_sqrt.measurable fun _ h => by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt h.2

lemma axis_ae (i : Fin k) (f : L2Simplex k) :
    (axis i f : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] fun x => x i * f x :=
  MemLp.coeFn_toLp (axis_memLp i id measurable_id (fun _ h => (abs_of_nonneg h.1).le.trans h.2) f)

lemma rootAxis_ae (i : Fin k) (f : L2Simplex k) :
    (rootAxis i f : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] fun x => √(x i) * f x :=
  MemLp.coeFn_toLp (axis_memLp i _ Real.continuous_sqrt.measurable (fun _ h => by
    rw [abs_of_nonneg (sqrt_nonneg _)]; simpa using Real.sqrt_le_sqrt h.2) f)

lemma axis_symm (i : Fin k) (f g : L2Simplex k) : ⟪axis i f,g⟫ = ⟪f,axis i g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [axis_ae i f,axis_ae i g] with x hx hy
  simp only [hx,hy,Real.inner_apply]; ring

lemma axis_form (i : Fin k) (f : L2Simplex k) : ⟪axis i f,f⟫ = coordMass f i := by
  rw [L2.inner_def,coordMass]
  apply integral_congr_ae
  filter_upwards [axis_ae i f] with x hx
  simp only [hx,Real.inner_apply]; ring

lemma rootAxis_form (i : Fin k) (f g : L2Simplex k) :
    ⟪rootAxis i f, rootAxis i g⟫ = ⟪axis i f,g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rootAxis_ae i f,rootAxis_ae i g,axis_ae i f,
    ae_restrict_mem (simplex_measurableSet k)] with x h₁ h₂ h₃ hx
  simp only [h₁,h₂,h₃,Real.inner_apply]
  linear_combination f x * g x * Real.sq_sqrt (hx.1 i)

lemma coord_rootAxis (i : Fin k) (f : L2Simplex k) :
    coordMass (rootAxis i f) i = ‖axis i f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,coordMass]
  apply integral_congr_ae
  filter_upwards [rootAxis_ae i f,axis_ae i f,ae_restrict_mem (simplex_measurableSet k)]
    with x h₁ h₂ hx
  simp only [h₁,h₂,Real.inner_apply,mul_pow,Real.sq_sqrt (hx.1 i)]; ring

private lemma axis_comm_aux (i j : Fin (n+1)) (hij : j ≠ i) (a : ℝ → ℝ)
    (X : L2Simplex (n+1) →ₗ[ℝ] L2Simplex (n+1))
    (hX : ∀ f, (X f : (Fin (n+1) → ℝ) → ℝ) =ᵐ[μSimplex (n+1)] fun x => a (x j) * f x)
    (f : L2Simplex (n+1)) : A_op i (X f) = X (A_op i f) := by
  apply Lp.ext
  filter_upwards [A_op_ae_eq i (X f),A_raw_ae_congr i (hX f),hX (A_op i f),A_op_ae_eq i f]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  unfold A_raw T_op
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have he : (i.insertNth (α := fun _ => ℝ) s (fun l => x (i.succAbove l))) j = x j := by
    revert hij
    refine i.succAboveCases ?_ ?_ j
    · exact fun h => (h rfl).elim
    · intro l _; rw [Fin.insertNth_apply_succAbove]
  unfold onSimplex
  by_cases hx : i.insertNth s (fun l => x (i.succAbove l)) ∈ simplex (n+1) <;> simp [hx,he]

theorem axis_comm {i j : Fin (n+1)} (h : j ≠ i) (f : L2Simplex (n+1)) :
    A_op i (axis j f) = axis j (A_op i f) :=
  axis_comm_aux i j h id _ (axis_ae j) f

lemma rootAxis_comm {i j : Fin (n+1)} (h : j ≠ i) (f : L2Simplex (n+1)) :
    A_op i (rootAxis j f) = rootAxis j (A_op i f) :=
  axis_comm_aux i j h Real.sqrt _ (rootAxis_ae j) f

def groupAxis (S : Finset (Fin k)) : L2Simplex k →ₗ[ℝ] L2Simplex k :=
  ∑ i ∈ S, axis i

lemma groupAxis_ae (S : Finset (Fin k)) (f : L2Simplex k) :
    (groupAxis S f : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] fun x => (∑ i ∈ S, x i)*f x := by
  induction S using Finset.induction_on with
  | empty => simp only [groupAxis,sum_empty,LinearMap.zero_apply,zero_mul]; exact Lp.coeFn_zero ℝ 2 (μSimplex k)
  | @insert i S hi ih =>
    rw [show groupAxis (insert i S) = axis i + groupAxis S from sum_insert hi,LinearMap.add_apply]
    filter_upwards [ih,axis_ae i f,Lp.coeFn_add (axis i f) (groupAxis S f)] with x hx hy hz
    rw [hz,Pi.add_apply,hx,hy,sum_insert hi,add_mul]

lemma groupAxis_form (S : Finset (Fin k)) (f : L2Simplex k) :
    ⟪groupAxis S f,f⟫ = ∑ i ∈ S, coordMass f i := by
  simp only [groupAxis,LinearMap.sum_apply,sum_inner,axis_form]

lemma groupAxis_symm (S : Finset (Fin k)) (f g : L2Simplex k) :
    ⟪groupAxis S f,g⟫ = ⟪f,groupAxis S g⟫ := by
  simp only [groupAxis,LinearMap.sum_apply,sum_inner,inner_sum,axis_symm]

lemma groupAxis_norm (S : Finset (Fin k)) (f : L2Simplex k) :
    ‖groupAxis S f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [groupAxis_ae S f, ae_restrict_mem (simplex_measurableSet k)] with x he hx
  simp only [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sum_nonneg (s:=S) (fun i _ => hx.1 i))]
  exact mul_le_of_le_one_left (abs_nonneg _) ((sum_le_univ_sum_of_nonneg hx.1).trans hx.2)

lemma groupAxis_comm {i : Fin (n+1)} {S : Finset (Fin (n+1))} (hi : i ∉ S)
    (f : L2Simplex (n+1)) : A_op i (groupAxis S f) = groupAxis S (A_op i f) := by
  simp only [groupAxis,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun j hj => axis_comm (by rintro rfl; contradiction) f

end
end MaynardTaoAnalytic
