module

public import MaynardTaoAnalytic.TensorHypotheses

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Move the exponential weight from the fiber length to the
marginal. The diagonal terms are absorbed on the simplex. -/
open Relative Set
variable {n : ℕ} {F : Vec n → ℝ}

lemma totalX_pos {x : Vec n} (h : x ∈ unitCube n) : 0 ≤ totalX x :=
  Finset.sum_nonneg fun i _ => (h i trivial).1

lemma totalZ_le {x : Vec n} (h : x ∈ unitCube n) : ∑ i,x i^2 ≤ totalX x^2 := by
  have hx (i) : x i ≤ totalX x :=
    Finset.single_le_sum (fun j _ => (h j trivial).1) (Finset.mem_univ i)
  have he : (∑ i,x i * totalX x) = totalX x^2 := by rw [← Finset.sum_mul,sq];rfl
  refine le_trans (Finset.sum_le_sum ?_) he.le
  intro i _
  rw [sq];exact mul_le_mul_of_nonneg_left (hx _) (h i trivial).1

lemma restricted_bdd {g : Vec n → ℝ} (hg : Continuous g) :
    BFn ((unitCube n).indicator g) := by
  obtain ⟨C,hC⟩ := (unitCube_isCompact n).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨hg.measurable.indicator (unitCube_isCompact _).measurableSet,
    |C|,abs_nonneg _,fun x => ?_⟩
  by_cases hx : x ∈ unitCube n
  · rw [indicator_of_mem hx];exact (hC x hx).trans (le_abs_self _)
  simp [hx]

lemma times_fit (hf : Fit 1 F) {v : Vec n → ℝ} (hv : Continuous v) :
    Fit 1 (fun x => v x*F x) := by
  have he : (fun x => v x*F x) = fun x => (unitCube n).indicator v x*F x := by
    ext x;by_cases h : F x = 0
    · simp [h]
    rw [indicator_of_mem (simplex_subset_unitCube n (hf.supp x h))]
  refine ⟨?_,fun x h => hf.supp x (right_ne_zero_of_mul h)⟩
  rw [he];exact (restricted_bdd hv).mul hf.toBFn

lemma sum_bdd {ι : Type} (S : Finset ι) {u : ι → Vec n → ℝ}
    (hu : ∀ i,BFn (u i)) : BFn (fun x => ∑ i ∈ S,u i x) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (BFn.const (α:=Vec n) 0)
  | @insert i S hi ih => simp only [Finset.sum_insert hi];exact (hu i).add ih

namespace Data
variable (s : Data)

def tilt (F : Vec n → ℝ) (x : Vec n) := exp (-(s.σ*totalX x)/2)*F x
def rate (L : ℝ) := s.q-s.r+s.r*L
def costAt (i : Fin n) (F : Vec n → ℝ) (x : Vec n) :=
  s.T*(s.pot (x i)*(s.tilt F x)^2 + s.rate (remLen x+x i)*x i*F x^2)

lemma tilt_fit (hf : Fit 1 F) : Fit 1 (s.tilt F) :=
  times_fit hf (by unfold totalX;fun_prop)

lemma cost_bdd (hf : Fit 1 F) (i : Fin n) : BFn (s.costAt i F) := by
  have h₁ := (times_fit (s.tilt_fit hf) (v:=fun x => s.pot (x i))
    (by unfold pot;fun_prop)).toBFn.mul (s.tilt_fit hf).toBFn
  have h₂ := (times_fit hf (v:=fun x => s.rate (remLen x+x i)*x i)
    (by unfold rate remLen;fun_prop)).toBFn.mul hf.toBFn
  unfold costAt
  simpa only [sq,mul_assoc] using (BFn.const s.T).mul (h₁.add h₂)

lemma sum_cost (x : Vec n) (F : Vec n → ℝ) :
    (∑ i,s.costAt i F x) = s.T*((s.B*totalX x-s.C*∑ i,x i^2)*(s.tilt F x)^2+
      (s.q*totalX x-s.r*totalX x^2+s.r*∑ i,x i^2)*F x^2) := by
  have he (i) : s.rate (remLen x+x i)*x i = (s.q-s.r*totalX x)*x i+s.r*x i^2 := by
    unfold rate totalX remLen;ring
  simp only [costAt,pot,he,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul,Finset.sum_sub_distrib]
  unfold totalX;ring

variable {s}
lemma Valid.total_cost (h : Valid s) (hf : Fit 1 F) :
    (∑ i,cube (s.costAt i F)) ≤ s.T*(square F - s.A*square (s.tilt F)) := by
  have hg := (s.tilt_fit hf).toBFn
  have hi := sum_bdd Finset.univ (s.cost_bdd hf)
  have he : (∑ i,cube (s.costAt i F)) = cube (fun x => ∑ i,s.costAt i F x) :=
    (integral_finsetSum _ (fun i _ => cube_int (s.cost_bdd hf i))).symm
  rw [he,square,square,← cube_scal,← cube_sub hf.toBFn.sq ((BFn.const _).mul hg.sq),← cube_scal]
  refine cube_mono hi ((BFn.const _).mul (hf.toBFn.sq.sub ((BFn.const _).mul hg.sq)))
    (fun x hx => ?_)
  rw [sum_cost]
  by_cases hz : F x = 0
  · simp [tilt,hz]
  have ht : totalX x ∈ I := ⟨totalX_pos hx,(hf.supp x hz).2⟩
  have hc := h.curve ht (Finset.sum_nonneg fun _ _ => sq_nonneg _) (totalZ_le hx)
  have hx' : exp (s.σ*totalX x)*(s.tilt F x)^2 = F x^2 := by
    rw [tilt,mul_pow,sq (exp _),← exp_add,← mul_assoc,← exp_add,
      show s.σ*totalX x+(-(s.σ*totalX x)/2 + -(s.σ*totalX x)/2)=0 by ring,exp_zero,one_mul]
  apply mul_le_mul_of_nonneg_left _ h.tpos.le
  have hv := mul_le_mul_of_nonneg_right hc (sq_nonneg (s.tilt F x))
  rw [mul_right_comm (exp _) _ ((s.tilt F x)^2),hx'] at hv
  linarith only [hv]

end Data

end
end MaynardTaoAnalytic.Low

