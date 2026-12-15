module

public import MeshContinuous

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A global Lipschitz estimate for the price correction on the
positive quadrant, uniform in the dimension of the simplex. -/
variable {h b c : Tab} {p q : ℝ}

lemma inner_product (g : Guard h b c) (i : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 5) (hq : q ≤ 5) :
    |p*extend h i p-q*extend h i q| ≤ 10000*|p-q| := by
  have ht := slide_bdd (fun j => bounded_abs (g.range i j)) (by norm_num) (80*p) (80*q)
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 80)] at ht
  rw [←inner_ext h i hp',←inner_ext h i hq] at ht
  rw [show p*extend h i p-q*extend h i q =
    p*(extend h i p-extend h i q)+(p-q)*extend h i q by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp]
  linarith only [mul_le_mul_of_nonneg_left ht hp,
    mul_le_mul_of_nonneg_right hp' (abs_nonneg (p-q)),
    mul_le_mul_of_nonneg_left (extend_abs g i q) (abs_nonneg (p-q)),abs_nonneg (p-q)]

lemma tail_product (g : Guard h b c) (i : ℕ) (hp : 5 ≤ p) :
    p*extend h i p =
      if i=0 then min (p/20) 1 else if i<300 then -(54/100) else 0 := by
  have h₀ : 0 < p := by linarith only [hp]
  rw [outer_ext g i hp,outside]
  split_ifs
  · rw [mul_min_of_nonneg _ _ h₀.le,mul_div_cancel₀ _ h₀.ne',mul_one_div]
  · rw [mul_div_cancel₀ _ h₀.ne']
  · rw [mul_zero]

lemma outer_product (g : Guard h b c) (i : ℕ) (hp : 5 ≤ p) (hq : 5 ≤ q) :
    |p*extend h i p-q*extend h i q| ≤ 10000*|p-q| := by
  have h₀ := abs_le.mp (le_refl |p-q|)
  have h₁ := abs_nonneg (p-q)
  rw [tail_product g i hp,tail_product g i hq,abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

lemma cross_product (g : Guard h b c) (i : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 5) (hq : 5 ≤ q) :
    |p*extend h i p-q*extend h i q| ≤ 10000*|p-q| := by
  refine (abs_sub_le _ (5*extend h i 5) _).trans ?_
  have h₁ := inner_product g i hp hp' le_rfl
  have h₂ := outer_product g i (le_refl 5) hq
  rw [abs_of_nonpos (sub_nonpos.mpr hp')] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr hq)] at h₂
  rw [abs_of_nonpos (sub_nonpos.mpr (hp'.trans hq))]
  linarith only [h₁,h₂]

lemma marked_lip (g : Guard h b c) (i : ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p*extend h i p-q*extend h i q| ≤ 10000*|p-q| := by
  rcases le_total p 5 with ha|ha <;> rcases le_total q 5 with hb|hb
  · exact inner_product g i hp ha hb
  · exact cross_product g i hp ha hb
  · rw [abs_sub_comm,abs_sub_comm p];exact cross_product g i hq hb ha
  exact outer_product g i ha hb

lemma test_lip (g : Guard h b c) (s p t q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    q*test h t q-p*test h s p ≤ 16000*(|s-t|+|q-p|) := by
  have hh (i) : |q*extend h i q| ≤ 80 := by
    have he := extend_product g i hq
    exact abs_le.mpr ⟨by linarith only [he.1],he.2⟩
  have hu := slide_bdd hh (by norm_num) (100*t) (100*s)
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100),abs_sub_comm t s] at hu
  have hv := slide_values (fun i => marked_lip g i hq hp) (100*s)
  have hm (x u : ℝ) : x*test h u x = line (fun i => x*extend h i x) (100*u) := by
    rw [test,line,line,mix_mul]
  rw [hm,hm]
  linarith only [(abs_le.mp hu).2,(abs_le.mp hv).2,abs_nonneg (q-p)]

theorem regular (g : Guard h b c) : DirectUpper.Regular (test h) (82+2*16000) := by
  have h₁ (s p : ℝ) (_ : 0 ≤ s) (hp : 0 ≤ p) := (test_product g s hp).1
  have h₂ (s p : ℝ) (_ : 0 ≤ s) (hp : 0 ≤ p) := (test_product g s hp).2
  exact ⟨test_cont g,by norm_num,fun s p _ _ => bounded_abs (test_range g s p),h₁,h₂,
    fun s _ _ _ hp _ hx => test_guard g s hp hx,
    DirectUpper.motion_of_lipschitz (by norm_num) h₁ h₂
      (fun s p t q _ hp _ hq => test_lip g s p t q hp hq)⟩

end
end XorOpenProblems.PriceTable
