module

public import MaynardTaoAnalytic.CornerBounds

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Quadratic algebra of the corner form, including an extra
nonnegative multiple of the coordinate moment. -/
open Set Relative
variable {f g : ℝ → ℝ} {c d : ℝ}

def wPair (f g : ℝ → ℝ) := ∫ x in I,x*(f x*g x)
def joint (d : ℝ) (f g : ℝ → ℝ) := d*wPair f g + P f g
def form1 (d : ℝ) (f : ℝ → ℝ) := d*W f + P f f
def total1 (f : ℝ → ℝ) := ∫ x in I,f x
def ip (f g : ℝ → ℝ) := total1 (fun x => f x*g x)
def size (f : ℝ → ℝ) := total1 (fun x => f x^2)
def sqrDist (f g : ℝ → ℝ) := total1 (fun x => (f x-g x)^2)

lemma ip_sym (f g) : ip f g = ip g f := by simp only [ip,mul_comm]
lemma ip_self (f) : ip f f = size f := by simp only [ip,size,sq]

lemma wPair_corner (f g) : wPair f g = corner (fun p => f p.1*g p.1) :=
  (corner_diag (fun x => f x*g x)).symm

lemma W_corner (f) : W f = corner (fun p => f p.1^2) := (corner_diag (fun x => f x^2)).symm

lemma W_expand (hf : BFn f) (hg : BFn g) (c : ℝ) :
    W (fun x => f x+c*g x) = W f + 2*c*wPair f g + c^2*W g := by
  have h₁ := hf.comp (β:=ℝ × ℝ) measurable_fst
  have h₂ := hg.comp (β:=ℝ × ℝ) measurable_fst
  have he : (fun p : ℝ × ℝ => (f p.1+c*g p.1)^2) =
      fun p => (f p.1^2+2*c*(f p.1*g p.1))+c^2*g p.1^2 := by ext;ring
  rw [W_corner,W_corner f,W_corner g,wPair_corner,he,
    corner_add (h₁.sq.add ((BFn.const _).mul (h₁.mul h₂))) ((BFn.const _).mul h₂.sq),
    corner_add h₁.sq ((BFn.const _).mul (h₁.mul h₂)),corner_scale,corner_scale]

lemma P_expand (hf : BFn f) (hg : BFn g) (c : ℝ) :
    P (fun x => f x+c*g x) (fun x => f x+c*g x) = P f f+2*c*P f g+c^2*P g g := by
  have h₁ := hf.comp (β:=ℝ × ℝ) measurable_fst
  have h₂ := hg.comp (β:=ℝ × ℝ) measurable_fst
  have h₃ := hf.comp (β:=ℝ × ℝ) measurable_snd
  have h₄ := hg.comp (β:=ℝ × ℝ) measurable_snd
  have he : (fun p : ℝ × ℝ => (f p.1+c*g p.1)*(f p.2+c*g p.2)) =
      fun p => (f p.1*f p.2+c*(f p.1*g p.2+g p.1*f p.2))+c^2*(g p.1*g p.2) := by ext;ring
  have hc := (h₁.mul h₄).add (h₂.mul h₃)
  have hz := P_symm hf hg
  unfold P at *
  rw [he,corner_add ((h₁.mul h₃).add ((BFn.const _).mul hc)) ((BFn.const _).mul (h₂.mul h₄)),
    corner_add (h₁.mul h₃) ((BFn.const _).mul hc),corner_scale,corner_scale,
    corner_add (h₁.mul h₄) (h₂.mul h₃),← hz]
  ring

lemma form_expand (hf : BFn f) (hg : BFn g) (c d : ℝ) :
    form1 d (fun x => f x+c*g x) = form1 d f+2*c*joint d f g+c^2*form1 d g := by
  unfold form1 joint
  rw [W_expand hf hg,P_expand hf hg];ring

lemma form_lower (hf : BFn f) (d : ℝ) : (d-1/2)*W f ≤ form1 d f := by
  have h := (D_bounds hf).1;unfold D at h;unfold form1;linarith
lemma form_nonneg (hf : BFn f) (hd : 1/2 ≤ d) : 0 ≤ form1 d f :=
  (mul_nonneg (sub_nonneg.mpr hd) (W_nonneg f)).trans (form_lower hf d)

lemma quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : ∀ x : ℝ,0 ≤ a+2*x*b+x^2*c) : b^2 ≤ a*c := by
  rcases hc.eq_or_lt with h|h
  · have hq := hp (-(a+1)/(2*b))
    by_cases hb : b = 0
    · rw [hb,zero_pow (by decide)];exact mul_nonneg ha hc
    rw [← h,mul_zero,add_zero,show 2*(-(a+1)/(2*b))*b = -(a+1) by field_simp] at hq
    linarith
  have hq := hp (-b/c)
  have he : a+2*(-b/c)*b+(-b/c)^2*c = a-b^2/c := by field_simp;ring
  rw [he] at hq
  exact (div_le_iff₀ h).mp (sub_nonneg.mp hq)

lemma form_cs (hf : BFn f) (hg : BFn g) (hd : 1/2 ≤ d) :
    joint d f g ^ 2 ≤ form1 d f * form1 d g := by
  refine quadratic_nonneg (form_nonneg hf hd) (form_nonneg hg hd) fun x => ?_
  rw [← form_expand hf hg]
  exact form_nonneg (hf.add ((BFn.const _).mul hg)) hd

end
end MaynardTaoAnalytic.Low

