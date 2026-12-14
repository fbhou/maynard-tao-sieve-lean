module

public import MaynardTaoAnalytic.TensorCube

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Commuting orthogonal projections on raw functions on the cube.
All identities are pointwise or finite-volume integral identities. -/
open Set Relative
variable {n : ℕ} {f g : Vec n → ℝ} {z : ℝ → ℝ}

def coefficient (z : ℝ → ℝ) (i : Fin n) (f : Vec n → ℝ) (x : Vec n) :=
  ∫ t in I,z t*f (Function.update x i t)
def project (z : ℝ → ℝ) (i : Fin n) (f : Vec n → ℝ) (x : Vec n) :=
  z (x i)*coefficient z i f x

lemma replace_meas (i : Fin n) :
    Measurable (fun p : Vec n × ℝ => Function.update p.1 i p.2) := by fun_prop

lemma coeff_bdd (hz : BFn z) (i : Fin n) (hf : BFn f) : BFn (coefficient z i f) :=
  ((hz.comp measurable_snd).mul (hf.comp (replace_meas i))).integrate uni

lemma proj_bdd (hz : BFn z) (i : Fin n) (hf : BFn f) : BFn (project z i f) :=
  (hz.comp (measurable_pi_apply i)).mul (coeff_bdd hz i hf)

lemma coeff_update (z : ℝ → ℝ) (i : Fin n) (f : Vec n → ℝ) (x : Vec n) (t : ℝ) :
    coefficient z i f (Function.update x i t) = coefficient z i f x := by
  simp [coefficient]

lemma proj_update (z : ℝ → ℝ) (i : Fin n) (f : Vec n → ℝ) (x : Vec n) (t : ℝ) :
    project z i f (Function.update x i t) = z t * coefficient z i f x := by
  rw [project,Function.update_self,coeff_update]

lemma proj_idem (h : size z = 1) (i : Fin n) (f : Vec n → ℝ) :
    project z i (project z i f) = project z i f := by
  ext x
  rw [project,project]
  congr 1
  unfold coefficient
  simp_rw [proj_update z i f,← mul_assoc,← sq,integral_mul_const]
  change size z * coefficient z i f x = _
  rw [h,one_mul];rfl

lemma proj_sub (hz : BFn z) (i : Fin n) (hf : BFn f) (hg : BFn g) :
    project z i (fun x => f x-g x) = fun x => project z i f x-project z i g x := by
  ext x
  have hx (F) (hF : BFn F) :=
    (hz.mul (hF.comp (u:=fun t => Function.update x i t) (by fun_prop))).intervalInt 0 1
  simp only [project,coefficient,mul_sub,integral_sub (hx f hf) (hx g hg)]

lemma proj_comm (hz : BFn z) (i j : Fin n) (hf : BFn f) :
    project z i (project z j f) = project z j (project z i f) := by
  by_cases he : i = j
  · subst j;rfl
  ext x
  have hh : Integrable (fun p : ℝ × ℝ => z p.1 * z p.2 *
      f (Function.update (Function.update x i p.1) j p.2)) (uni.prod uni) :=
    (((hz.comp measurable_fst).mul (hz.comp measurable_snd)).mul
      (hf.comp (u:=fun p : ℝ × ℝ => Function.update (Function.update x i p.1) j p.2)
        (by fun_prop))).int _
  have hm (k l : Fin n) (hkl : k ≠ l) :
      project z k (project z l f) x = z (x k)*z (x l) *
        ∫ s in I,∫ t in I,z s*z t * f (Function.update (Function.update x k s) l t) := by
    simp only [project,coefficient,Function.update_of_ne hkl.symm]
    simp_rw [mul_left_comm (z _) (z (x l))]
    simp only [← mul_assoc,← integral_const_mul]
  rw [hm i j he,hm j i (Ne.symm he),mul_comm (z (x j)) (z (x i)),integral_integral_swap hh]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [mul_comm (z t) (z s),Function.update_comm he]

lemma proj_pair {f g : Vec (n+1) → ℝ} (hz : BFn z) (i : Fin (n+1))
    (hf : BFn f) (hg : BFn g) :
    cube (fun x => f x*project z i g x) =
      cube (fun x => coefficient z i f x*coefficient z i g x) := by
  rw [cube_fiber (hf.mul (proj_bdd hz i hg)) i]
  apply cube_congr
  intro x _
  simp only [proj_update,← mul_assoc,integral_mul_const]
  congr 1
  unfold coefficient
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

lemma proj_square {f : Vec (n+1) → ℝ} (hz : BFn z) (h : size z = 1) (i : Fin (n+1))
    (hf : BFn f) : square (project z i f) = cube (fun x => coefficient z i f x ^ 2) := by
  have hh := proj_pair hz i (proj_bdd hz i hf) hf
  have ht (x) : coefficient z i (project z i f) x = coefficient z i f x := by
    rw [coefficient]
    simp_rw [proj_update z i f,← mul_assoc,← sq,integral_mul_const]
    change size z * _ = _
    rw [h,one_mul]
  simp only [ht,← sq] at hh
  exact hh

end
end MaynardTaoAnalytic.Low

