module

public import MaynardTaoAnalytic.FiberTests
public import MaynardTaoAnalytic.SectionLimit
public import MaynardTaoAnalytic.AppendedWeights

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An exact section comparison. Pairings use ambient functions and
a continuous multiplier of the last coordinate. This avoids differentiating
the family of maximizers or selecting measurable representatives of sections. -/
open Set
variable {n : ℕ} {w v : ℝ → ℝ}

structure Nice (w : ℝ → ℝ) : Prop where
  meas : Measurable w
  cont : ContinuousOn w (Icc 0 1)

lemma Nice.mul (hw : Nice w) (hv : Nice v) : Nice (fun t => w t * v t) :=
  ⟨hw.meas.mul hv.meas,hw.cont.mul hv.cont⟩

lemma Nice.sub (hw : Nice w) (hv : Nice v) : Nice (fun t => w t - v t) :=
  ⟨hw.meas.sub hv.meas,hw.cont.sub hv.cont⟩

lemma Nice.sq (hw : Nice w) : Nice (fun t => w t ^ 2) :=
  ⟨hw.meas.pow_const _,hw.cont.pow _⟩

lemma Nice.sqrt (hw : Nice w) : Nice (fun t => √(w t)) :=
  ⟨Real.continuous_sqrt.measurable.comp hw.meas,hw.cont.sqrt⟩

lemma nice_const (r : ℝ) : Nice (fun _ => r) := ⟨measurable_const,continuousOn_const⟩

lemma nice_den (T m : ℝ) : Nice (denom T m) := by
  unfold denom;constructor <;> fun_prop

lemma den_pos {m T t : ℝ} (hm : 0 ≤ m) (ht : m < T) (hx : t ∈ Icc (0:ℝ) 1) :
    0 < denom T m t := lt_of_lt_of_le (sub_pos.mpr ht) (denom_lower hm hx.1)

lemma Nice.over {m T : ℝ} (hw : Nice w) (hm : 0 ≤ m) (ht : m < T) :
    Nice (fun t => w t / denom T m t) :=
  ⟨hw.meas.div (nice_den _ _).meas,hw.cont.div (nice_den _ _).cont
    fun _ hx => (den_pos hm ht hx).ne'⟩

variable (f g : L2Simplex (n+1))
def form (w : ℝ → ℝ) (f g : L2Simplex (n+1)) : ℝ :=
  ∫ x, w (x (Fin.last n)) * (f x * g x) ∂μSimplex (n+1)

lemma Nice.mem (hw : Nice w) :
    MemLp (fun x => w (x (Fin.last n)) * f x) 2 (μSimplex (n+1)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.cont
  refine ((Lp.memLp f).const_mul C).mono
    (((hw.meas.comp (measurable_pi_apply (Fin.last n))).aestronglyMeasurable).mul
      (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hC _ (simplex_subset_unitCube _ hx (Fin.last n) trivial)).trans (le_abs_self _)) (norm_nonneg _)

lemma Nice.int (hw : Nice w) : Integrable
    (fun x => w (x (Fin.last n)) * (f x * g x)) (μSimplex (n+1)) := by
  simp only [← mul_assoc]; exact (hw.mem f).integrable_mul (Lp.memLp g)

def Nice.act (hw : Nice w) (f : L2Simplex (n+1)) : L2Simplex (n+1) := (hw.mem f).toLp _

lemma Nice.ae (hw : Nice w) : (hw.act f : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)]
    fun x => w (x (Fin.last n)) * f x := MemLp.coeFn_toLp (hw.mem f)

lemma Nice.pair (hw : Nice w) : ⟪hw.act f,g⟫ = form w f g := by
  rw [L2.inner_def,form]
  apply integral_congr_ae
  filter_upwards [hw.ae f] with x hx
  rw [Real.inner_apply,hx,mul_assoc]

lemma Nice.pair₂ (hw : Nice w) : ⟪hw.act f,hw.act g⟫ = form (fun t => w t^2) f g := by
  rw [L2.inner_def,form]
  apply integral_congr_ae
  filter_upwards [hw.ae f,hw.ae g] with x hx hy
  rw [Real.inner_apply,hx,hy];ring

lemma Nice.norm (hw : Nice w) : ‖hw.act f‖^2 = form (fun t => w t^2) f f := by
  rw [← real_inner_self_eq_norm_sq,hw.pair₂]

lemma form_one : form (fun _ => 1) f g = ⟪f,g⟫ := by
  simp only [form,L2.inner_def,Real.inner_apply,one_mul]

lemma form_congr (he : EqOn w v (Icc 0 1)) : form w f g = form v f g := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
  rw [he (simplex_subset_unitCube _ hx (Fin.last n) trivial)]

lemma form_sub (hw : Nice w) (hv : Nice v) :
    form (fun t => w t-v t) f g = form w f g - form v f g := by
  simp only [form,sub_mul,integral_sub (hw.int f g) (hv.int f g)]

lemma form_scale (r : ℝ) : form (fun t => r*w t) f g = r * form w f g := by
  simp only [form,mul_assoc,integral_const_mul]

lemma Nice.comm (hw : Nice w) (i : Fin n) :
    A_op i.castSucc (hw.act f) = hw.act (A_op i.castSucc f) := by
  apply Lp.ext
  filter_upwards [A_op_ae_eq i.castSucc (hw.act f),A_raw_ae_congr i.castSucc (hw.ae f),
    hw.ae (A_op i.castSucc f),A_op_ae_eq i.castSucc f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  unfold A_raw T_op
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  have he : i.castSucc.insertNth (α:=fun _ => ℝ) s (fun j => x (i.castSucc.succAbove j)) =
      Function.update x i.castSucc s := Fin.insertNth_removeNth i.castSucc s x
  unfold onSimplex
  simp only [he]
  by_cases hm : Function.update x i.castSucc s ∈ simplex (n+1) <;>
    simp [hm,Function.update_of_ne (Fin.castSucc_ne_last i).symm]

end
end MaynardTaoAnalytic.Append

