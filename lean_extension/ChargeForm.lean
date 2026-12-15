module

public import ChargeSymmetry

@[expose] public section

namespace XorOpenProblems.Charge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Gap
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An index-one condition forces positivity of a Schur complement at each
strictly negative test. Apply this to iterated limits of the boundary trials. -/
open Finset

variable {n : ℕ}

lemma form_combine (a b : ℝ) (f g h : L2Simplex (n+1)) :
    form n (a • f - b • g) h = a*form n f h - b*form n g h := by
  simp only [form, inner_sub_left, real_inner_smul_left]
  ring

lemma form_diagonal (a b : ℝ) (f g : L2Simplex (n+1)) :
    form n (a • f - b • g) (a • f - b • g) =
      a^2 * form n f f - 2*a*b * form n f g + b^2 * form n g g := by
  rw [form_combine,form_symm f,form_symm g,form_combine,form_combine,form_symm g f]
  ring

def schur (n : ℕ) (y f g : L2Simplex (n+1)) : ℝ :=
  (-form n y y)*form n f g + form n f y * form n g y

lemma schur_symm (y f g : L2Simplex (n+1)) : schur n y f g = schur n y g f := by
  unfold schur
  rw [form_symm f g,mul_comm (form n f y)]

lemma schur_add (y f g z : L2Simplex (n+1)) :
    schur n y (f+g) z = schur n y f z + schur n y g z := by
  simp only [schur,form_add]
  ring

lemma schur_pairwise (y : L2Simplex (n+1)) (hp : ∀ f,0 ≤ schur n y f f)
    (f g : L2Simplex (n+1)) :
    schur n y f g ≤ (schur n y f f + schur n y g g)/2 := by
  have h := hp ((1:ℝ) • f - (1:ℝ) • g)
  rw [schur,form_diagonal,form_combine] at h
  unfold schur
  linarith only [h]

lemma schur_sum_left (y f : L2Simplex (n+1)) {m : ℕ} (u : Fin m → L2Simplex (n+1)) :
    schur n y (∑ i,u i) f = ∑ i,schur n y (u i) f := by
  simp only [schur,form,sum_inner,Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_mul]

lemma orth_nonneg (hb : second n ≤ Mk_val (n+1)) (w : L2Simplex (n+2))
    (ho : ⟪w,Fhat (units_pos (n+2))⟫ = 0) : 0 ≤ form (n+1) w w := by
  have h := previous_upper (units_pos (n+2)) w
  rw [ho,real_inner_comm w (A_u _ w)] at h
  rw [form,real_inner_self_eq_norm_sq]
  linarith only [h,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖)]

lemma schur_nonneg (hb : second n ≤ Mk_val (n+1)) (y : L2Simplex (n+2))
    (hy : form (n+1) y y < 0) (f : L2Simplex (n+2)) : 0 ≤ schur (n+1) y f f := by
  let v := Fhat (units_pos (n+2))
  let a := ⟪y,v⟫
  let b := ⟪f,v⟫
  have ha : a ≠ 0 := fun h => hy.not_ge (orth_nonneg hb y h)
  have ho : ⟪a • f - b • y,v⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hw := orth_nonneg hb _ ho
  rw [form_diagonal] at hw
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero ha)
  have h := add_nonneg (mul_nonneg (neg_nonneg.mpr hy.le) hw)
    (sq_nonneg (a * form (n+1) f y-b * form (n+1) y y))
  unfold schur
  linarith only [h]

lemma sum_trial_form (v : CSimplex (n+1)) (he : A_u (units (n+1)) (toL2 v) =
    Mk_val (n+1) • toL2 v) (y : CSimplex (n+2)) :
    Tendsto (fun j => form (n+1) (toL2 (total (trial v j))) (toL2 y)) atTop
       (𝓝 (-⟪toL2 (total (column v)),toL2 y⟫)) := by
  simp_rw [total_form,total_pair]
  exact trial_form v he (total y)

lemma trial_control (v : CSimplex (n+1))
    (he : A_u (units (n+1)) (toL2 v) = Mk_val (n+1) • toL2 v)
    (y : CSimplex (n+2)) (hy : form (n+1) (toL2 y) (toL2 y) < 0)
    (hp : ∀ f, 0 ≤ schur (n+1) (toL2 y) f f) :
    ∃ C, ∀ k, schur (n+1) (toL2 y) (toL2 (total (trial v k))) (toL2 (total (trial v k))) ≤ C := by
  obtain ⟨D,hD⟩ := diagonal_bound v he
  let X := fun k i => permL2 (sw i) (toL2 (trial v k))
  have ht (i : Fin (n+2)) : ∃ C, ∀ k, schur (n+1) (toL2 y) (X k i) (X k i) ≤ C := by
    obtain ⟨R,hR⟩ := ((trial_form v he (rot (sw i) y)).pow 2).bddAbove_range
    refine ⟨-form (n+1) (toL2 y) (toL2 y)*D+R,fun k => ?_⟩
    have hb : form (n+1) (toL2 (trial v k)) (toL2 (rot (sw i) y)) ^ 2 ≤ R :=
      hR (Set.mem_range_self k)
    rw [rot_toL2] at hb
    unfold X
    rw [schur, sw_form, sw_form i _ (toL2 y),permL2_mul,
        show sw i * sw i = 1 from Equiv.swap_mul_self _ _,permL2_one, ← sq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hD k) (neg_nonneg.mpr hy.le)) hb
  choose R hr using ht
  refine ⟨∑ i,∑ j,(R i+R j)/2,fun k => ?_⟩
  rw [total_toL2,schur_sum_left]
  apply sum_le_sum
  intro i _
  rw [schur_symm,schur_sum_left]
  apply sum_le_sum
  intro j _
  refine (schur_pairwise _ hp _ _).trans ?_
  linarith only [hr i k,hr j k]

def Inequality (v : CSimplex n) :=
  ∀ y : CSimplex (n+1),
    0 ≤ (↑(n+1:ℕ):ℝ) * coeff n * form n (toL2 y) (toL2 y) +
      ⟪toL2 (total (column v)),toL2 y⟫^2

theorem charge_necessary (v : CSimplex (n+1)) (hv : ‖toL2 v‖=1)
    (he : A_u (units (n+1)) (toL2 v) = Mk_val (n+1) • toL2 v)
    (hs : ∀ σ, permL2 σ (toL2 v) = toL2 v) (hb : second n ≤ Mk_val (n+1)) :
    Inequality v := by
  intro y
  by_cases h : 0 ≤ form (n+1) (toL2 y) (toL2 y)
  · have hc : 0 ≤ coeff (n+1) :=
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Mk_val_nonneg _))
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc) h) (sq_nonneg _)
  have hp := schur_nonneg hb (toL2 y) (lt_of_not_ge h)
  obtain ⟨C,hC⟩ := trial_control v he y (lt_of_not_ge h) hp
  let V := total (column v)
  let f := fun k => toL2 (total (trial v k))
  let d := form (n+1) (toL2 y) (toL2 y)
  let a := ⟪toL2 V,toL2 y⟫
  let L := fun i => -d * (-⟪toL2 V,f i⟫) + (-a)*form (n+1) (f i) (toL2 y)
  have hL (i : ℕ) :
      Tendsto (fun j => schur (n+1) (toL2 y) (f i) (f j)) atTop (𝓝 (L i)) := by
    simp_rw [schur_symm (toL2 y) (f i)]
    exact ((sum_trial_form v he (total (trial v i))).const_mul (-d)).add
      ((sum_trial_form v he y).mul_const _)
  have ht : Tendsto (fun i => ⟪toL2 V, f i⟫) atTop
      (𝓝 (((n+2:ℕ):ℝ)*coeff (n+1))) := by
    have hf := total_fixed V (total_column_fixed v hs)
    have hw := (trial_pair v V).const_mul ((n+2:ℕ):ℝ)
    rw [show ⟪toL2 v,toL2 (section0 V)⟫ = coeff (n+1) from charge_corner v hv he] at hw
    refine hw.congr fun i => ?_
    unfold f
    rw [real_inner_comm (toL2 (total (trial v i))) (toL2 V),total_pair,hf,real_inner_smul_right]
  have hz : Tendsto L atTop
      (𝓝 (-d * (-(((n+2:ℕ):ℝ)*coeff (n+1))) + (-a)*(-a))) :=
    (ht.neg.const_mul (-d)).add ((sum_trial_form v he y).const_mul (-a))
  have hw := nonneg_iterated_limit (schur (n+1) (toL2 y)) (schur_symm _) (schur_add _)
    hp f L hC hL hz
  change 0 ≤ ((n+2:ℕ):ℝ)*coeff (n+1)*d + a^2
  linarith only [hw]

end
end XorOpenProblems.Charge

