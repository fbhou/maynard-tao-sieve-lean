module

public import MaynardTaoAnalytic.RowPair
public import MaynardTaoAnalytic.MarginalAngle
public import MaynardTaoAnalytic.ImplicitFormula

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Symmetric nonnegative trials at arbitrary radii. -/
variable {n : ℕ} {R S a : ℝ}

structure Test (R : ℝ) (F : Vec n → ℝ) : Prop extends Fit R F where
  sym : Sym F
  pos : ∀ x,0 ≤ F x

lemma Test.zero (n : ℕ) (R : ℝ) : Test R (fun _ : Vec n => (0:ℝ)) :=
  ⟨⟨BFn.const _,fun _ h => (h rfl).elim⟩,fun _ _ => rfl,fun _ => le_rfl⟩

lemma Test.scale {F : Vec n → ℝ} (hf : Test R F) (ha : 0 ≤ a) :
    Test R (fun x => a*F x) :=
  ⟨hf.toFit.scale a, fun x σ => congrArg (a * ·) (hf.sym x σ),
    fun x => mul_nonneg ha (hf.pos x)⟩

lemma Test.wider {F : Vec n → ℝ} (hf : Test R F) (hs : R ≤ S) : Test S F :=
  ⟨hf.toFit.widen hs,hf.sym,hf.pos⟩

lemma Test.cap {F : Vec n → ℝ} (hf : Test R F) {A : Set (Vec n)}
    (ha : MeasurableSet A) (he : ∀ x,∀ σ : Equiv.Perm (Fin n),x ∘ σ ∈ A ↔ x ∈ A) :
    Test R (A.indicator F) := by
  refine ⟨⟨hf.toBFn.cut ha,fun x hx => hf.supp x ?_⟩,?_,?_⟩
  · by_contra h
    exact hx (by simp [Set.indicator,h])
  · intro x σ
    simp only [Set.indicator,he,hf.sym x σ]
  intro x
  by_cases h : x ∈ A <;> simp [h,hf.pos]

variable {F : Vec (n+1) → ℝ}

lemma row_join (h : Sym F) (t : ℝ) (x : Vec n) : row F t x = F (Rates.join t x) :=
  h.insert _ t x

lemma Test.marg (hf : Test R F) : Test R (marginal F) := by
  refine ⟨hf.toFit.marg,?_,fun _ => integral_nonneg fun _ => hf.pos _⟩
  intro x σ
  simp_rw [marginal,row_join hf.sym,hf.sym.extend]

lemma Test.energy (hf : Test R F) (i : Fin (n+1)) :
    Empirical.energy i F = mass (marginal F) := by
  have h := slice_integrable i (hf.toFit.prod (hf.toFit.line_bdd i))
  rw [Empirical.energy,slice_integral i (hf.toFit.prod (hf.toFit.line_bdd i)),
      integral_integral_swap h,mass]
  apply integral_congr_ae
  filter_upwards with y
  have he (t : ℝ) : line i F (i.insertNth t y) = marginal F y := by
    unfold line marginal
    apply integral_congr_ae
    filter_upwards with u
    have hi : Function.update (i.insertNth (α:=fun _ => ℝ) t y) i u = i.insertNth u y := by
      ext j
      refine i.succAboveCases ?_ ?_ j
      · simp
      intro k;rw [Function.update_of_ne (i.succAbove_ne k)]
      simp
    rw [hi,hf.sym.insert,row_join hf.sym]
  simp only [he,hf.sym.insert,integral_mul_const,sq]
  simp_rw [marginal,row_join hf.sym]

lemma Test.power (hf : Test R F) :
    Rates.power F = (↑(n+1:ℕ):ℝ)*mass (marginal F) := by
  simp only [Rates.power,hf.energy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma Test.bound (hf : Test R F) (hr : 0 < R) :
    (↑(n+1:ℕ):ℝ)*mass (marginal F) ≤ R * Mk_val (n+1) * mass F := by
  have h := qForm_bound hf.toFit hr (fun _ => 1)
  rw [←hf.power]
  simp only [qForm,one_mul,M_var_any] at h
  exact h

lemma dilate_top (hr : 0 < R) (n : ℕ) :
    ∃ F : Vec (n+1) → ℝ,Test R F ∧ 0 < mass F ∧
      (↑(n+1:ℕ):ℝ)*mass (marginal F) = R * Mk_val (n+1) * mass F := by
  obtain ⟨g⟩ := ground_exists n
  let f := g.raw
  let F : Vec (n+1) → ℝ := fun x => f (R⁻¹ • x)
  have h := Rates.ground_trial g
  have hg : Test 1 f := by
    obtain ⟨B,hB,hb⟩ := h.bdd
    refine ⟨⟨⟨h.meas,B,hB,fun x => ?_⟩,h.supp⟩,h.sym,h.pos⟩
    rw [abs_of_nonneg (h.pos _)]
    exact hb _
  have hf : Test R F := by
    refine ⟨⟨hg.toBFn.comp (by fun_prop),fun x hx => ?_⟩,fun x σ => hg.sym (R⁻¹ • x) σ,fun _ => g.pos _⟩
    have ho := (mem_scaledSimplex_smul hr _).mpr (hg.supp _ hx)
    rwa [smul_inv_smul₀ hr.ne'] at ho
  have he : F ∘ shift 0 R = f := by
    ext x
    have hu : shift 0 R x = R • x := by ext;simp [shift]
    rw [Function.comp_apply,hu]
    exact congrArg f (inv_smul_smul₀ hr.ne' x)
  have hm : mass F = R^(n+1) := by
    rw [mass,shift_integral 0 hr]
    change R^(n+1)*mass (F ∘ shift 0 R) = _
    rw [he,h.unit,mul_one]
  have hi : h.toRegular.trial.lift = g.v := Lp.ext (h.toRegular.trial.ae.trans g.ae.symm)
  have hp : Rates.power f = Mk_val (n+1) := by
    rw [h.toRegular.power_eq,hi,Rates.quotient,g.eig,real_inner_smul_right,real_inner_self_eq_norm_sq,
      g.unit,one_pow,mul_one]
  have hE (i : Fin (n+1)) : energy i F = R^(n+1)*(R*energy i f) := by
    rw [energy,shift_integral 0 hr]
    simp_rw [line_shift 0 hr,he]
    unfold energy
    conv_rhs => rhs; rw [← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [show F (shift 0 R x) = f x from congrFun he x]
    ring
  refine ⟨F,hf,by rw [hm]; positivity,?_⟩
  rw [←hf.power,Rates.power]
  simp_rw [hE,←Finset.mul_sum]
  rw [show ∑ i,energy i f = Mk_val (n+1) from hp,hm]
  ring

end
end XorOpenProblems.Ladder
