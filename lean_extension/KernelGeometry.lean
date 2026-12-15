module

public import Centered

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform bounds under a change of the radius, and a class of
Lipschitz functions closed under the fiber operations. -/
variable {n : ℕ} {r R a t B L : ℝ}

def vol (n : ℕ) := volume.real (simplex n)
lemma vol_pos (n : ℕ) : 0 < vol n :=
  ENNReal.toReal_pos (volume_simplex_pos n).ne' (volume_simplex_lt_top n).ne
lemma scaled_vol {r : ℝ} (hr : 0 < r) (n : ℕ) :
    volume.real (scaledSimplex n r) = r^n * vol n := by
  let w : Vec n → ℝ := (scaledSimplex n r).indicator (fun _ => 1)
  have he := scale_integral hr w
  have hz (x : Vec n) : w (r • x) = (simplex n).indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ simplex n
    · exact (indicator_of_mem ((mem_scaledSimplex_smul hr x).mpr hx) _).trans
        (indicator_of_mem hx (fun _ => (1:ℝ))).symm
    exact (indicator_of_notMem (mt (mem_scaledSimplex_smul hr x).mp hx) _).trans
       (indicator_of_notMem hx _).symm
  simp_rw [hz] at he
  unfold w at he
  rw [integral_indicator (scaledSimplex_measurableSet _ _),
      integral_indicator (simplex_measurableSet _),setIntegral_const,setIntegral_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact he

lemma scaled_le (n : ℕ) (hr : r ≤ R) : scaledSimplex n r ⊆ scaledSimplex n R :=
  fun _ h => ⟨h.1,h.2.trans hr⟩

lemma shell_vol (n : ℕ) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1) :
    volume.real (scaledSimplex n R \ scaledSimplex n r) ≤ (R-r)*n*vol n := by
  have hR0 := hr.trans_le hrR
  rw [measureReal_sdiff (scaled_le n hrR) (scaledSimplex_measurableSet _ _)
      (scaled_finite n R),scaled_vol hR0,scaled_vol hr,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (vol_pos _).le
  have h := abs_pow_sub_pow_le R r n
  rw [abs_of_nonneg hr.le,abs_of_nonneg hR0.le,max_eq_left hrR,
      abs_of_nonneg (sub_nonneg.mpr hrR)] at h
  exact ((le_abs_self _).trans h).trans (mul_le_of_le_one_right
    (mul_nonneg (sub_nonneg.mpr hrR) (Nat.cast_nonneg _)) (pow_le_one₀ hR0.le hR))

lemma moving {f g : Vec n → ℝ} (hf : BFn f) (hg : BFn g)
    (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (ht : R-r ≤ t) (hw : ∀ y,|g y| ≤ B)
    (hfg : ∀ y ∈ scaledSimplex n r,|f y-g y| ≤ L*t) :
    |(∫ y in scaledSimplex n r,f y)-(∫ y in scaledSimplex n R,g y)| ≤
       ((L+B*n)*vol n)*t := by
  have ht' := (sub_nonneg.mpr hrR).trans ht
  have h₁ : |(∫ y in scaledSimplex n r,f y)-(∫ y in scaledSimplex n r,g y)| ≤ L*t*vol n := by
    rw [← integral_sub (hf.on (scaled_finite _ _)) (hg.on (scaled_finite _ _)),
        ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (scaled_finite _ _))
      (fun x hx => by rw [Real.norm_eq_abs]; exact hfg x hx)).trans ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono (scaled_le n (hrR.trans hR))
        (volume_simplex_lt_top n).ne) (mul_nonneg hL ht')
  have h₂ : |(∫ y in scaledSimplex n R,g y)-(∫ y in scaledSimplex n r,g y)| ≤ B*(t*n*vol n) := by
    rw [← setIntegral_sdiff (scaledSimplex_measurableSet _ _) (hg.on (scaled_finite _ _))
      (scaled_le n hrR),←Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr (scaled_finite _ _)))
      (fun x _ => by rw [Real.norm_eq_abs];exact hw x)).trans ?_
    exact mul_le_mul_of_nonneg_left ((shell_vol n hr hrR hR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
        (vol_pos _).le)) hB
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def Smooth (f : CSimplex n) := ∃ C : ℝ, 0 ≤ C ∧
    ∀ x y, |f x - f y| ≤ C*l1Dist x.1 y.1

lemma smooth_zero (n : ℕ) : Smooth (0 : CSimplex n) :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

variable {f g : CSimplex n}

lemma Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,q⟩ := hg
  refine ⟨C+D,by positivity,fun x y => ?_⟩
  rw [add_apply,add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x y) (q x y))

lemma Smooth.smul (hf : Smooth f) (c : ℝ) : Smooth (c • f) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨|c| * C,by positivity,fun x y => ?_⟩
  change |c*f x-c*f y| ≤ _
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg _)

lemma Smooth.sub (hf : Smooth f) (hg : Smooth g) : Smooth (f-g) := by
  have he : f-g=f+(-1:ℝ) • g := by
    ext x
    change f x-g x=f x+(-1:ℝ)*g x
    ring
  rw [he]
  exact hf.add (hg.smul (-1))

lemma Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth (f*g) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,q⟩ := hg
  refine ⟨C*‖g‖+‖f‖*D,by positivity,fun x y => ?_⟩
  change |f x*g x-f y*g y| ≤ _
  rw [show f x*g x-f y*g y=(f x-f y)*g x+f y*(g x-g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have ht := l1Dist_nonneg x.1 y.1
  exact (add_le_add (mul_le_mul (h x y) (g.norm_coe_le_norm x) (abs_nonneg _) (mul_nonneg hC ht))
    (mul_le_mul (f.norm_coe_le_norm y) (q x y) (abs_nonneg _) (norm_nonneg _))).trans_eq
      (by ring)

lemma Smooth.axis {v : CSimplex (n+1)} (hv : Smooth v) (i : Fin (n+1)) :
    Smooth (A_C_op i v) := by
  obtain ⟨C,hC,h⟩ := hv
  exact ⟨_,add_nonneg (norm_nonneg v) hC,A_C_op_lipschitz i hC h⟩

lemma Smooth.node (hf : Smooth f) (i : Fin (n+1)) : Smooth (node i f) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun x y => (h (eraseMap i x) (eraseMap i y)).trans
    (mul_le_mul_of_nonneg_left ?_ hC)⟩
  unfold l1Dist
  conv_rhs => rw [Fin.sum_univ_succAbove _ i]
  exact le_add_of_nonneg_left (abs_nonneg _)

lemma smooth_sum {α : Type} (s : Finset α) (f : α → CSimplex n)
    (hf : ∀ i, Smooth (f i)) : Smooth (∑ i ∈ s,f i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact smooth_zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi];exact (hf i).add ih

end
end XorOpenProblems.Count

