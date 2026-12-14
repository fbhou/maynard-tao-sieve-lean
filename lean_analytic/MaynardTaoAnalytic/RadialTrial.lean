module

public import MaynardTaoAnalytic.BoundedFunctions

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Raw weighted quadratic forms at arbitrary radii. -/
open Set Finset
variable {n : ℕ} {R : ℝ} {F G : Vec n → ℝ}

def qForm (a : Fin n → ℝ) (F : Vec n → ℝ) := ∑ i, a i * energy i F
def dot (F G : Vec n → ℝ) := ∫ x,F x*G x

structure Fit (R : ℝ) (F : Vec n → ℝ) : Prop extends BFn F where
  supp : ∀ x, F x ≠ 0 → x ∈ scaledSimplex n R

lemma scaled_finite (n : ℕ) (R : ℝ) : volume (scaledSimplex n R) ≠ ⊤ := by
  have hsub : scaledSimplex n R ⊆ Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) R) := by
    intro y hy i _
    exact ⟨hy.1 i, le_trans (single_le_sum (fun j _ => hy.1 j) (mem_univ i)) hy.2⟩
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [volume_pi_pi]
  exact ENNReal.prod_lt_top fun i _ => by simp [Real.volume_Icc]

lemma Fit.int {H : Vec n → ℝ} (hf : Fit R F) (hh : BFn H)
    (h : ∀ x,F x = 0 → H x = 0) : Integrable H := by
  exact hh.extInt (scaledSimplex_measurableSet _ R) (scaled_finite _ R)
    (fun x hx => hf.supp x (mt (h x) hx))

lemma Fit.square (hf : Fit R F) : Integrable (fun x => F x ^ 2) :=
  hf.int hf.toBFn.sq (fun _ h => by simp [h])

lemma Fit.prod (hf : Fit R F) (hg : BFn G) : Integrable (fun x => F x * G x) :=
  hf.int (hf.toBFn.mul hg) (fun _ h => by simp [h])

lemma Fit.widen (hf : Fit R F) {S : ℝ} (hs : R ≤ S) : Fit S F :=
  ⟨hf.toBFn,fun x h => ⟨(hf.supp x h).1,(hf.supp x h).2.trans hs⟩⟩

lemma Fit.scale (hf : Fit R F) (c : ℝ) : Fit R (fun x => c*F x) :=
  ⟨(BFn.const _).mul hf.toBFn,fun x h => hf.supp x (right_ne_zero_of_mul h)⟩

lemma Fit.trial (hf : Fit 1 F) : Trial F := ⟨hf.meas,hf.square,hf.supp⟩

lemma Fit.line_range (hf : Fit R F) (i : Fin n) (x : Vec n) {t : ℝ}
    (ht : F (Function.update x i t) ≠ 0) : t ∈ Icc (0:ℝ) R := by
  obtain ⟨h₁,h₂⟩ := hf.supp _ ht
  simpa using (show Function.update x i t i ∈ Icc (0:ℝ) R from
    ⟨h₁ i,(single_le_sum (fun j _ => h₁ j) (mem_univ i)).trans h₂⟩)

lemma Fit.line_eq (hf : Fit R F) (i : Fin n) (x : Vec n) :
    line i F x = ∫ t in Icc (0:ℝ) R,F (Function.update x i t) := by
  rw [line,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Icc (0:ℝ) R
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h];exact not_ne_iff.mp (mt (hf.line_range i x) h)

lemma Fit.line_bdd (hf : Fit R F) (i : Fin n) : BFn (line i F) := by
  have he : line i F = fun x => ∫ t in Icc (0:ℝ) R,F (Function.update x i t) :=
    funext (hf.line_eq i)
  rw [he]
  exact (hf.toBFn.comp (u:=fun p : Vec n × ℝ => Function.update p.1 i p.2)
    (by fun_prop)).integrate (volume.restrict (Icc (0:ℝ) R))

lemma qForm_bound (hf : Fit R F) (hr : 0 < R) (a : Fin n → ℝ) :
    qForm a F ≤ R * M_var_any a * mass F := by
  cases n with
  | zero => simp [qForm,M_var_any]
  | succ n =>
    let g := F ∘ shift 0 R
    have hg : Trial g := by
      have hh : Fit 1 g := by
        refine ⟨hf.toBFn.comp (by unfold shift;fun_prop),fun x h => ?_⟩
        apply (mem_scaledSimplex_smul hr _).mp
        rw [show R • x = shift 0 R x by ext;simp [shift]]
        exact hf.supp _ h
      exact hh.trial
    have hE (i) : energy i F = R^(n+1)*(R*energy i g) := by
      rw [energy,shift_integral 0 hr]
      simp_rw [line_shift 0 hr]
      unfold energy g
      conv_rhs => rhs; rw [← integral_const_mul]
      congr 2;ext x
      simp only [Function.comp_apply];ring
    have hq : qForm a F = R^(n+1)*R*⟪hg.lift,A_u a hg.lift⟫ := by
      rw [qForm,inner_A_u_self,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hE,hg.energy_eq,inner_A_op_self];ring
    rw [hq,mass,shift_integral 0 hr]
    have h := mul_le_mul_of_nonneg_left (inner_A_u_le_M_var a hg.lift)
      (by positivity : 0 ≤ R^(n+1)*R)
    rw [hg.norm] at h
    refine h.trans_eq ?_
    change R^(n+1)*R*(M_var a * ∫ x,g x^2) = R*M_var a*(R^(n+1)*∫ x,g x^2)
    ring

lemma qForm_scale (a : Fin n → ℝ) (c : ℝ) (F : Vec n → ℝ) :
    qForm a (fun x => c*F x) = c^2 * qForm a F := by
  rw [qForm,qForm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [energy,line,integral_const_mul]
  rw [mul_left_comm (c^2)]
  apply congrArg (fun a' : ℝ => a i * a')
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma mass_scale (c : ℝ) (F : Vec n → ℝ) : mass (fun x => c*F x) = c^2 * mass F := by
  simp only [mass,mul_pow,integral_const_mul]

end
end MaynardTaoAnalytic.Relative

