module

public import MaynardTaoAnalytic.CellTrial

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Translate every active coordinate and rescale the remaining radius. -/
variable {n : ℕ} {F : Vec n → ℝ} {t R : ℝ}

def shift (t d : ℝ) (x : Vec n) : Vec n := fun i => d*x i + t

lemma shift_integral (t : ℝ) {d : ℝ} (hd : 0 < d) (F : Vec n → ℝ) :
    (∫ x, F x) = d^n * ∫ x, F (shift t d x) := by
  rw [← integral_add_right_eq_self F (fun _ => t)]
  exact scale_integral hd _

lemma line_shift (t : ℝ) {d : ℝ} (hd : 0 < d) (i : Fin n) (x : Vec n) (F : Vec n → ℝ) :
    line i F (shift t d x) = d * line i (F ∘ shift t d) x := by
  let G y := F (Function.update (shift t d x) i (y+t))
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
    (fun z : ℝ => G (d*z)) hd.le
  simp only [Module.finrank_self,pow_one,smul_eq_mul,mul_inv_cancel_left₀ hd.ne'] at h
  have he : line i F (shift t d x) = ∫ y,G y :=
    (integral_add_right_eq_self (fun y => F (Function.update (shift t d x) i y)) t).symm
  rw [he,h,line]
  congr 2;ext y
  apply congrArg F
  ext j
  by_cases hj : j = i
  · subst j;simp [shift]
  · simp [shift,hj]

theorem translated_bound (hf : Trial F)
    (hx : ∀ x,F x ≠ 0 → (∀ i, t < x i) ∧ ∑ i,x i ≤ R) :
    ∑ i, energy i F ≤ Mk_val n * ∫ x, (R - n*t) * F x ^ 2 := by
  cases n with
  | zero => simp [Mk_val]
  | succ n =>
    by_cases hz : ∀ x,F x = 0
    · simp [energy,hz]
    push Not at hz
    let d := R - (↑(n+1:ℕ):ℝ)*t
    have hd : 0 < d := by
      obtain ⟨x,he⟩ := hz
      obtain ⟨ht,hr⟩ := hx x he
      have hh := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty (fun i _ => ht i)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      exact sub_pos.mpr (hh.trans_le hr)
    let G := F ∘ shift t d
    have hg : Trial G := by
      refine ⟨hf.meas.comp (by unfold shift;fun_prop),?_,fun x h => ?_⟩
      · have hm := measurePreserving_add_right (volume : Measure (Vec (n+1))) (fun _ => t)
        exact integrable_comp_pos_smul hd (hm.integrable_comp_of_integrable hf.sq)
      · obtain ⟨ht,hr⟩ := hx _ h
        change (∑ i,shift t d x i) ≤ R at hr
        simp only [shift,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hr
        constructor
        · intro i
          have hi : t < d*x i+t := ht i
          exact (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ d*x i) hd)
        · apply le_of_mul_le_mul_left _ hd
          unfold d at *;linarith
    have hE (i) : energy i F = d^(n+1)*(d*energy i G) := by
      rw [energy,shift_integral t hd]
      simp_rw [line_shift t hd]
      unfold energy G
      conv_rhs => rhs; rw [← integral_const_mul]
      congr 2;ext x
      simp only [Function.comp_apply];ring
    rw [integral_const_mul,shift_integral t hd]
    simp_rw [hE,← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left hg.total (show 0 ≤ d^(n+1)*d by positivity)
    change d^(n+1)*(d*∑ i, energy i G) ≤ Mk_val (n+1)*(d*(d^(n+1)*∫ x,G x^2))
    linarith

end
end MaynardTaoAnalytic.Empirical
