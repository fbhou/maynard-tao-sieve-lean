module

public import MaynardTaoAnalytic.CubeFibers

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The planar direction controls every unweighted marginal fiber.
In dimension three the tensor bound is exactly the previous norm. -/
open Set Relative Gap
variable {n : ℕ} {z ψ : ℝ → ℝ} {a : ℝ} {f : Vec (n+1) → ℝ}

def normalized (ψ : ℝ → ℝ) (x : ℝ) := ψ x / √(size ψ)

lemma normalized_bdd (h : BFn ψ) : BFn (normalized ψ) := by
  change BFn (fun x => ψ x/√(size ψ))
  simp only [div_eq_mul_inv];exact h.mul (BFn.const _)

lemma normalized_unit (h : 0 < size ψ) : size (normalized ψ) = 1 := by
  simp only [normalized,size,total1,div_pow,integral_div]
  change size ψ / √(size ψ) ^ 2 = 1
  rw [sq_sqrt h.le,div_self h.ne']

lemma ip_normalized (h : 0 < size ψ) (g : ℝ → ℝ) :
    ip (normalized ψ) g ^ 2 = ip ψ g ^ 2/size ψ := by
  unfold ip total1 normalized
  simp only [div_mul_eq_mul_div,integral_div,div_pow,sq_sqrt h.le]

lemma cube_interaction (hf : Fit 1 f) (i : Fin (n+1)) :
    (∫ x,interaction i f x) = cube (interaction i f) := by
  exact cube_ext hf _ fun x h => by simp [interaction,crossTerm,h]

lemma fiber_rank (hz : BFn z) (hf : Fit 1 f)
    (h : ∀ (g : ℝ → ℝ),BFn g → ∀ L ∈ I,gain L g ≤ a*(lineTest L z g)^2)
    (i : Fin (n+1)) :
    (∫ x,interaction i f x) ≤ a*cube (fun x => coefficient z i f x^2) := by
  rw [cube_interaction hf,← cube_scal]
  refine cubewise (interaction_bdd hf i) ((BFn.const _).mul (coeff_bdd hz i hf.toBFn).sq)
    i fun y hy => ?_
  simp only [interaction_along hf i hy,coeff_along,setIntegral_const,Measure.real,I,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,one_mul]
  have hi : remLen y ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun j _ => (hy j trivial).1)
  have he : ip z (along i f y) = lineTest (remLen y) z (along i f y) :=
    along_int hf i hy (g:=fun t => z t*along i f y t) (fun t ht => by rw [ht,mul_zero])
  rw [he]
  rcases le_or_gt 0 (remLen y) with hl|hl
  · exact h _ (slice_bdd hf.toBFn i y) _ ⟨hl,hi⟩
  simp [gain,lineTest,Icc_eq_empty_of_lt hl]

theorem normalized_line (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (g : ℝ → ℝ) (hg : BFn g) (L : ℝ) (hL : L ∈ I) :
    gain L g ≤ a*(lineTest L (normalized ψ) g)^2 := by
  have h := line_comparison hg hL.1 (hp.all_intervals ha ha' hL)
  have hs := hp.size_pos (by linarith)
  simp only [sub_self,zero_mul,add_zero] at h
  have he : lineTest L (normalized ψ) g = lineTest L ψ g/√(size ψ) := by
    simp only [lineTest,normalized,div_mul_eq_mul_div,integral_div]
  rw [he,div_pow,sq_sqrt hs.le]
  exact h.trans_eq (by rw [div_div_eq_mul_div];ring)

theorem plane_tensor (n : ℕ) : Rank (n+1) (n*plane) := by
  obtain ⟨ψ,hp⟩ := plane_profile
  have ha : 0 < plane := by linarith [plane_range.1]
  let z := normalized ψ
  have hz := normalized_bdd hp.toBFn
  have hs := normalized_unit (hp.size_pos ha)
  apply rank_from_dot (tensor_bdd hz (n+1))
  intro F hF ho
  have hh : cube (fun x => F x*tensor z x) = 0 := by
    rw [← cube_ext hF.toFit _ (fun _ h => by rw [h,zero_mul])]
    exact ho
  have h₁ := tensor_bound hz hs hF.toBFn hh
  unfold marginalQ
  refine (Finset.sum_le_sum (fun i _ => fiber_rank hz hF.toFit
    (normalized_line hp plane_range.1 plane_range.2) i)).trans ?_
  rw [← Finset.mul_sum,cube_mass hF.toFit]
  exact (mul_le_mul_of_nonneg_left h₁ ha.le).trans_eq (by ring)

theorem second_three : second 1 = Mk_val 2 := by
  have h : Rank 2 plane := by simpa using plane_tensor 1
  have he : 1+plane = Mk_val 2 := by unfold plane;ring
  exact le_antisymm ((h.second_le he.ge).trans_eq he)
    ((boundary 1).symm.le.trans (B_const_le_lambda2 (units_pos 3)))

theorem dimension_three :
    spectrum ℝ (A_u (units 3)) ∩ Ioi (Mk_val 2) = {Mk_val 3} ∧
      gap 1 = Mk_val 3-Mk_val 2 ∧
      ∀ g : L2Simplex 3,A_u (units 3) g = Mk_val 3 • g →
        ∃ c : ℝ,g = c • Fhat (units_pos 3) := by
  have h := exact_of_second second_three.le
  refine ⟨h.1,h.2,fun g he => maximizer_unique (units_pos 3) ?_ he (Fhat_spec (units_pos 3)).2.2⟩
  exact norm_ne_zero_iff.mp (by rw [(Fhat_spec _).1];norm_num)

end
end MaynardTaoAnalytic.Low

