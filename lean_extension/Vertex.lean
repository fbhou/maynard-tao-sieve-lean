module

public import MaynardTaoAnalytic.UpperIsolate
public import MaynardTaoAnalytic.MarginalRank
public import MaynardTaoAnalytic.SmoothnessDecrease

@[expose] public section

/-!
# The zero-face identity

Move the whole simplex toward one vertex. Every line except the line of this
vertex commutes with the pullback up to the factor 1-t. The omitted interval
for the remaining line converges to the trace at its zero face.
-/
namespace XorOpenProblems.Face
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MeasureTheory Set Finset
open scoped RealInnerProductSpace Classical
noncomputable section

variable {k n : ℕ}

def corner (i : Fin k) : Vec k := fun j => if j = i then 1 else 0

lemma corner_mem (i : Fin k) : corner i ∈ simplex k := by
  constructor
  · intro j
    unfold corner
    split <;> norm_num
  · simp [corner]

lemma corner_sum (i : Fin k) : ∑ j, corner i j = 1 := by simp [corner]

def toward (i : Fin k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    C(↥(simplex k), ↥(simplex k)) where
  toFun x := ⟨segPt x.1 (corner i) t, segPt_mem_simplex x.2 (corner_mem i) ht.1 ht.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold segPt
    fun_prop

def atZero (i : Fin k) : C(↥(simplex k), ↥(simplex k)) where
  toFun x := ⟨Function.update x.1 i 0,
    (update_mem_simplex_iff i (fun l _ => x.2.1 l) _).mpr ⟨le_rfl, fiberUpper_nonneg i x.2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    intro j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      exact continuous_const
    · simp only [Function.update_of_ne h]
      exact (continuous_apply j).comp continuous_subtype_val

lemma upper_total (j : Fin k) (x : Vec k) :
    fiberUpper j x = 1 - (∑ l, x l) + x j := by
  unfold fiberUpper
  linarith only [Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)]

lemma upper_toward (i j : Fin k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : simplex k) :
    fiberUpper j (toward i t ht x).1 =
      (1-t) * fiberUpper j x.1 + t * corner i j := by
  change fiberUpper j (segPt x.1 (corner i) t) = _
  rw [upper_total, upper_total]
  simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
             ← mul_sum, corner_sum]
  ring

def integrand (j : Fin k) (f : CSimplex k) (x : simplex k) (a : ℝ) :=
  extSimplex f (Function.update x.1 j a)

lemma along {j : Fin k} {x : simplex k} (f : CSimplex k)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ fiberUpper j x.1) :
    IntervalIntegrable (integrand j f x) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  have hc : Continuous (fun u : ℝ => Function.update x.1 j u) := by
    apply continuous_pi
    intro i
    by_cases h : i = j
    · subst i
      exact by simpa only [Function.update_self] using continuous_id'
    · simp only [Function.update_of_ne h]
      exact continuous_const
  apply (continuousOn_extSimplex f).comp hc.continuousOn
  exact fun u hu => (update_mem_simplex_iff j (fun i _ => x.2.1 i) _).mpr
    ⟨ha.trans hu.1, hu.2.trans hb⟩

lemma shift_integrand (i j : Fin k) (f : CSimplex k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (x : simplex k) (a : ℝ) (ha : a ∈ Icc (0:ℝ) (fiberUpper j x.1)) :
    integrand j (f.compContinuous (toward i t ht)) x a =
      integrand j f (toward i t ht x) ((1-t)*a+t*corner i j) := by
  have hx := (update_mem_simplex_iff j (fun l _ => x.2.1 l) a).mpr ha
  have hz : Function.update (toward i t ht x).1 j ((1-t)*a+t*corner i j) =
      segPt (Function.update x.1 j a) (corner i) t := by
    change Function.update (segPt x.1 (corner i) t) j _ = _
    ext l
    by_cases h : l = j
    · subst l
      simp [segPt]
    · simp only [segPt, Function.update_of_ne h, Pi.add_apply, Pi.smul_apply]
  unfold integrand
  rw [extSimplex_of_mem _ hx, hz, extSimplex_of_mem _
       (segPt_mem_simplex hx (corner_mem i) ht.1 ht.2)]
  rfl

lemma moved_line (i j : Fin (n+1)) (f : CSimplex (n+1)) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (x : simplex (n+1)) :
    A_C_op j f (toward i t ht x) =
      (1-t) * A_C_op j (f.compContinuous (toward i t ht)) x +
      (∫ a in (0:ℝ)..t * corner i j, integrand j f (toward i t ht x) a) := by
  let b := fiberUpper j x.1
  let y := toward i t ht x
  let d := t * corner i j
  have hb : 0 ≤ b := fiberUpper_nonneg _ x.2
  have hd : 0 ≤ d := mul_nonneg ht.1 ((corner_mem i).1 j)
  have hu : fiberUpper j y.1 = (1-t)*b + d := upper_toward i j ht x
  have hv : d ≤ fiberUpper j y.1 :=
    hu.symm ▸ le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) hb)
  have hi : A_C_op j (f.compContinuous (toward i t ht)) x =
      ∫ a in (0:ℝ)..b, integrand j f y ((1-t)*a+d) := by
    rw [A_C_op_eq_intervalIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    exact fun a ha => shift_integrand i j f ht x a ha
  rw [hi, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add,
    mul_zero, zero_add, ← hu, A_C_op_eq_intervalIntegral]
  change (∫ a in (0:ℝ)..fiberUpper j y.1, integrand j f y a) = _
  exact (intervalIntegral.integral_add_adjacent_intervals
    (along (j := j) (x := y) f le_rfl hd hv)
    (along (j := j) (x := y) f hd hv le_rfl)).symm.trans (add_comm _ _)

lemma moved_sum (i : Fin (n+1)) (f : CSimplex (n+1)) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (x : simplex (n+1)) :
    A_u_C (units (n+1)) f (toward i t ht x) =
      (1-t) * A_u_C (units (n+1)) (f.compContinuous (toward i t ht)) x +
        ∫ a in (0:ℝ)..t, integrand i f (toward i t ht x) a := by
  simp only [A_u_C, units, sum_apply, one_smul]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => A_C_op j
     (f.compContinuous (toward i t ht)) x) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, A_C_op j f (toward i t ht x) =
      (1-t) * ∑ j ∈ univ.erase i, A_C_op j (f.compContinuous (toward i t ht)) x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [moved_line i j f ht x]
    simp [corner, ne_of_mem_erase hj]
  rw [he, moved_line i i f ht x]
  simp only [corner, ite_true, mul_one]
  ring

lemma ray_bound (i : Fin k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : simplex k) :
    dist (toward i t ht x) x ≤ t := by
  change dist (segPt x.1 (corner i) t) x.1 ≤ t
  apply (dist_pi_le_iff ht.1).mpr
  intro j
  have h0 := x.2.1 j
  have h1 := (simplex_subset_unitCube _ x.2 j trivial).2
  have h2 := (corner_mem i).1 j
  have h3 := (simplex_subset_unitCube _ (corner_mem i) j trivial).2
  change x.val j ≤ 1 at h1
  change corner i j ≤ 1 at h3
  rw [Real.dist_eq, abs_le]
  simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith only [ht.1, mul_le_mul_of_nonneg_left h0 ht.1,
    mul_le_mul_of_nonneg_left h1 ht.1, mul_le_mul_of_nonneg_left h2 ht.1,
    mul_le_mul_of_nonneg_left h3 ht.1]

lemma short_bound (i : Fin k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : simplex k)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) t) :
    dist (Function.update (toward i t ht x).1 i a) (atZero i x).1 ≤ t := by
  apply (dist_pi_le_iff ht.1).mpr
  intro j
  change dist (Function.update (toward i t ht x).1 i a j) (Function.update x.1 i 0 j) ≤ t
  by_cases h : j = i
  · subst j
    simpa [Real.dist_eq, abs_of_nonneg ha.1] using ha.2
  rw [Function.update_of_ne h, Function.update_of_ne h]
  exact (dist_pi_le_iff ht.1).mp (ray_bound i ht x) j

lemma near_face (i : Fin (n+1)) (f : CSimplex (n+1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1), 0 < t ∧
      let v := f.compContinuous (toward i t ht)
      ‖v - f‖ ≤ ε ∧
      ∀ x : simplex (n+1), ‖(∫ a in (0:ℝ)..t, integrand i f (toward i t ht x) a)
        - t * f (atZero i x)‖ ≤ ε*t := by
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨d,hd,h⟩ := (Metric.uniformContinuous_iff.mp hu) ε hε
  let t := min (d/2) 1
  have h₀ : 0 < t := lt_min (by linarith) one_pos
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨h₀.le,min_le_right _ _⟩
  have hm : t < d := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨t,ht,h₀,?_⟩
  constructor
  · apply (BoundedContinuousFunction.norm_le hε.le).mpr
    intro x
    change ‖f (toward i t ht x) - f x‖ ≤ ε
    rw [← dist_eq_norm]
    exact (h ((ray_bound i ht x).trans_lt hm)).le
  intro x
  let y := toward i t ht x
  have htop : t ≤ fiberUpper i y.1 := by
    rw [upper_toward i i ht x]
    simp only [corner, ite_true, mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) (fiberUpper_nonneg i x.2))
  have hI := along (j := i) (x := y) f le_rfl ht.1 htop
  have he : ‖∫ a in (0:ℝ)..t, integrand i f y a - f (atZero i x)‖ ≤ ε*|t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro a ha
    rw [uIoc_of_le ht.1] at ha
    have hq : a ∈ Icc (0:ℝ) t := ⟨ha.1.le,ha.2⟩
    have hy : Function.update y.1 i a ∈ simplex (n+1) :=
      (update_mem_simplex_iff i (fun j _ => y.2.1 j) a).mpr ⟨ha.1.le,ha.2.trans htop⟩
    rw [integrand, extSimplex_of_mem _ hy, ← dist_eq_norm]
    apply le_of_lt
    apply h
    exact (short_bound i ht x hq).trans_lt hm
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_of_pos h₀] at he
  exact he

/-- Exact zero-face pairing for any continuous eigenfunction. No positivity,
analyticity or differentiability of the eigenfunction is needed. -/
theorem trace_pair (i : Fin (n+1)) (f : CSimplex (n+1)) {lam : ℝ}
    (he : A_u (units (n+1)) (toL2 f) = lam • toL2 f) :
    ⟪toL2 (f.compContinuous (atZero i)), toL2 f⟫ = lam * ‖toL2 f‖^2 := by
  let F := toL2 f
  let z := f.compContinuous (atZero i)
  have heC : A_u_C (units (n+1)) f = lam • f := by
    apply toL2_injective
    rw [toL2_A_u_C,he,map_smul]
  suffices H : ∀ ε : ℝ, 0 < ε →
      |lam * ‖F‖^2 - ⟪toL2 z,F⟫| ≤ ε*((|lam|+1)*‖F‖) by
    let q := |lam * ‖F‖^2 - ⟪toL2 z,F⟫|
    let c := (|lam|+1)*‖F‖
    have hc : 0 ≤ c := by unfold c;positivity
    have hq : q ≤ 0 := by
      by_contra! h
      have hl : 0 < c+1 := by linarith
      have hx := H (q/(c+1)) (div_pos h hl)
      have hx' : q ≤ q/(c+1)*c := hx
      field_simp at hx'
      linarith
    have hz := abs_nonpos_iff.mp hq
    exact (sub_eq_zero.mp hz).symm
  intro ε hε
  obtain ⟨t,ht,ht0,hv,hw⟩ := near_face i f hε
  let v := f.compContinuous (toward i t ht)
  let e := lam • v - (1-t) • A_u_C (units (n+1)) v - t • z
  have hm : ‖e‖ ≤ ε*t := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le ht0.le)).mpr
    intro x
    have hx := moved_sum i f ht x
    rw [heC] at hx
    change lam * v x = (1-t)*A_u_C (units (n+1)) v x + _ at hx
    change ‖lam * v x - (1-t)*A_u_C (units (n+1)) v x - t*z x‖ ≤ ε*t
    rw [hx,add_sub_cancel_left]
    exact hw x
  have hsym : ⟪A_u (units (n+1)) (toL2 v),F⟫ = lam*⟪toL2 v,F⟫ := by
    have h := A_u_isSymmetric (units (n+1)) (toL2 v) (toL2 f)
    change ⟪A_u (units (n+1)) (toL2 v),toL2 f⟫ =
        ⟪toL2 v,A_u (units (n+1)) (toL2 f)⟫ at h
    rw [h, he, real_inner_smul_right]
  have hid : ⟪toL2 e,F⟫ = t*(lam*⟪toL2 v,F⟫-⟪toL2 z,F⟫) := by
    simp only [e,map_sub,map_smul,toL2_A_u_C,inner_sub_left,real_inner_smul_left,hsym]
    ring
  have hsmall : |lam*⟪toL2 v,F⟫-⟪toL2 z,F⟫| ≤ ε*‖F‖ := by
    have hu := (abs_real_inner_le_norm (toL2 e) F).trans
      (mul_le_mul_of_nonneg_right ((toL2_norm_le _).trans hm) (norm_nonneg F))
    rw [hid, abs_mul, abs_of_pos ht0] at hu
    exact le_of_mul_le_mul_left (by linarith only [hu]) ht0
  have hdiff : |⟪toL2 v,F⟫ - ‖F‖^2| ≤ ε*‖F‖ := by
    have hc : ‖toL2 v-F‖ ≤ ε := by
      unfold F
      rw [← map_sub]
      exact (toL2_norm_le _).trans hv
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hdiff (abs_nonneg lam)
  rw [← abs_mul, mul_sub] at hh
  rw [abs_le] at hsmall hh ⊢
  constructor <;> linarith only [hsmall.1,hsmall.2,hh.1,hh.2]

end
end XorOpenProblems.Face

