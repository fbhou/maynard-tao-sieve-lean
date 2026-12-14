module

public import MaynardTaoAnalytic.ProfileTransfer

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A common rank-one majorant for all contracted corner forms. -/
open Set Relative
variable {a L : ℝ} {ψ f : ℝ → ℝ}

def dil (ψ : ℝ → ℝ) (L x : ℝ) := ψ (L*x)
def Covers (d m : ℝ) (ψ : ℝ → ℝ) :=
  ∀ f,BFn f → (total1 f)^2-form1 d f ≤ (ip ψ f)^2/m

lemma scalar_cover {m s e F : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hf : 0 ≤ F) (he : e^2 ≤ (1-m)*F) :
    (s+e)^2-F ≤ s^2/m := by
  rw [le_div_iff₀ hm]
  rcases hm1.eq_or_lt with h|h
  · rw [h] at he ⊢
    have hz : e = 0 := by nlinarith
    rw [hz];linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [sq_nonneg ((1-m)*s-m*e),mul_le_mul_of_nonneg_left he hm.le]

lemma cover_of_error {m d : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hd : 1/2 ≤ d)
    (hψ : BFn ψ) (h : ∀ f,BFn f → err ψ f ^ 2 ≤ (1-m)*form1 d f) :
    Covers d m ψ := by
  intro f hf
  have he := scalar_cover (s:=ip ψ f) hm hm1 (form_nonneg hf hd) (h f hf)
  rwa [err_eq hψ hf,add_sub_cancel] at he

lemma abs_bdd (hf : BFn f) : BFn (fun x => |f x|) := by
  obtain ⟨B,hB,h⟩ := hf.bounded
  exact ⟨continuous_abs.measurable.comp hf.meas, B,hB,fun x => by rw [abs_abs];exact h x⟩

lemma abs_form (hf : BFn f) : form1 1 (fun x => |f x|) ≤ 4*form1 1 f := by
  have h := (D_bounds (abs_bdd hf)).2
  have he : W (fun x => |f x|) = W f := by simp only [W,sq_abs]
  rw [he] at h
  simpa only [form1,one_mul,D] using (h.trans (show 2*W f ≤ 4*D f by linarith [(D_bounds hf).1]))

lemma Profile.size_le (hp : Profile a ψ) (ha : 0 < a) : size ψ/a ≤ 1 := by
  have h := form_nonneg hp.toBFn (by norm_num : (1:ℝ)/2 ≤ 1)
  rw [hp.D_id] at h
  rw [div_le_one ha];nlinarith

lemma Profile.err_square (hp : Profile a ψ) (ha : 0 < a) (hf : BFn f) :
    err ψ f ^ 2 ≤ (1-size ψ/a)*form1 1 f := by
  have h := form_cs hf hp.toBFn (by norm_num : (1:ℝ)/2 ≤ 1)
  rw [hp.joint_id hf,hp.D_id] at h
  have h₁ : a*err ψ f^2 ≤ form1 1 f*(a-size ψ) := by
    apply le_of_mul_le_mul_left _ ha;linarith
  field_simp
  linarith

lemma Profile.interval_err (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hL : L ∈ I) (hf : BFn f) :
    let d := (1-L)/3
    |err (dil ψ L) f - (1-2*d)*err ψ f| ≤ d * err ψ (fun x => |f x|) := by
  intro d
  have h₁ := ((BFn.const 1).sub (hp.toBFn.comp (u:=fun x => L*x) (by fun_prop))).mul hf
  have h₂ := ((BFn.const 1).sub hp.toBFn).mul hf
  have h₃ := ((BFn.const 1).sub hp.toBFn).mul (abs_bdd hf)
  let v := fun x => (1-ψ (L*x))*f x - (1-2*d)*((1-ψ x)*f x)
  have hv : IntegrableOn v I := minusInt (h₁.intervalInt _ _) ((h₂.intervalInt _ _).integrable.const_mul _)
  unfold err total1 dil
  rw [← integral_const_mul,← integral_sub (h₁.intervalInt _ _) ((h₂.intervalInt _ _).integrable.const_mul _),
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (setIntegral_mono_on hv.integrable.abs ((h₃.intervalInt _ _).integrable.const_mul _)
      measurableSet_Icc (fun x hx => ?_))
  rw [← mul_assoc (1-2*d),← sub_mul,abs_mul,← mul_assoc d]
  exact mul_le_mul_of_nonneg_right (hp.deviation ha ha' hx hL) (abs_nonneg _)

theorem Profile.all_intervals (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hL : L ∈ I) : Covers 1 (size ψ/a) (dil ψ L) := by
  have ha0 : 0 < a := by linarith
  have hs := hp.size_le ha0
  have hd : BFn (dil ψ L) := hp.toBFn.comp (u:=fun x => L*x) (by fun_prop)
  refine cover_of_error (div_pos (hp.size_pos ha0) ha0) hs (by norm_num) hd ?_
  intro f hf
  let Z := (1-size ψ/a)*form1 1 f
  have hz : 0 ≤ Z := mul_nonneg (sub_nonneg.mpr hs) (form_nonneg hf (by norm_num))
  have h₁ : |err ψ f| ≤ √Z := by
    rw [← sqrt_sq_eq_abs];exact sqrt_le_sqrt (hp.err_square ha0 hf)
  have h₂ : err ψ (fun x => |f x|) ≤ 2*√Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hz]
    refine (hp.err_square ha0 (abs_bdd hf)).trans ?_
    exact (mul_le_mul_of_nonneg_left (abs_form hf) (sub_nonneg.mpr hs)).trans_eq (by unfold Z;ring)
  let d := (1-L)/3
  have h₃ := hp.interval_err ha ha' hL hf
  have hd0 : 0 ≤ d := by unfold d;linarith [hL.2]
  have he0 : 0 ≤ 1-2*d := by unfold d;linarith [hL.1]
  have he : |err (dil ψ L) f| ≤ √Z := by
    have hu := mul_le_mul_of_nonneg_left h₁ he0
    rw [← abs_of_nonneg he0,← abs_mul,abs_of_nonneg he0] at hu
    have hw := abs_sub_abs_le_abs_sub (err (dil ψ L) f) ((1-2*d)*err ψ f)
    change |_-(1-2*d)*_| ≤ d*_ at h₃
    linarith only [hu,hw,h₃,mul_le_mul_of_nonneg_left h₂ hd0]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq (sq_sqrt hz)

theorem plane_rank_one : ∃ ψ,Profile plane ψ ∧
    ∀ L ∈ I,Covers 1 (size ψ/plane) (dil ψ L) := by
  obtain ⟨ψ,h⟩ := plane_profile
  exact ⟨ψ,h,fun _ hL => h.all_intervals plane_range.1 plane_range.2 hL⟩

end
end MaynardTaoAnalytic.Low

