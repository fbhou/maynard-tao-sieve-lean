module

public import MaynardTaoAnalytic.BandRamp

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite variance bound for the empirical ramp and a first
moment bound for the tails of unbounded tests after truncation. -/
open Moments
variable {n : ℕ} {N T α lam : ℝ} {g : ℝ → ℝ} {f : L2Simplex (n+2)}

lemma cubic_bound (ha : 0 < α) (ha' : α ≤ 1/10) :
    1-3*α ≤ (1-α)^3 := by
  linarith only [mul_nonneg (sq_nonneg α) (show 0 ≤ 3-α by linarith)]

lemma cubic_test {y : ℝ} (ha : 0 < α) (ha' : α ≤ 1/10) (hp : 0 ≤ y) (h : y ≤ 1) :
    y+α ≤ (1-α)^3*(y+8*α) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cubic_bound ha ha') (by positivity : 0 ≤ y+8*α))
  nlinarith

lemma Params.ramp_bound (hp : Params n N T α) (hf : Branch lam f) (hg : Band g)
    (hl : lam ≤ T) :
    α * E f (fun x => ramp (N*T) α g x^2) ≤ N/α * ((T-lam)+T/N^2) := by
  have ha := hp.small
  have hc := hp.bound
  have hn := hp.npos
  let h := hg.ramp_test ha.le (N*T) (n+2)
  let z := h.act f
  have h₁ := hp.average hg z
  have h₂ : (mean g+8*α)*‖z‖^2 ≤ E z (avg (N*T) g) := hg.ramp_floor ha.le (N*T) f
  have h₃ := mul_le_mul_of_nonneg_right (cubic_test ha hc hg.mean_pos hg.mean_le)
    (sq_nonneg ‖z‖)
  have h₄ : α*‖z‖^2 ≤ N/α*defect T z := by
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂
      (pow_nonneg (by linarith : 0 ≤ 1-α) 3)]
  have h₅ := hf.localize hp.top h (sq_nonneg _) (hg.ramp_fix ha.le (N*T))
  have hmass : ‖z‖^2 ≤ 1 := by
    rw [show z = h.act f from rfl,h.norm]
    exact test_mass hf.unit (h.pow 2)
  rw [← hp.dim] at h₅
  rw [← h.norm]
  refine h₄.trans (mul_le_mul_of_nonneg_left (h₅.trans ?_) (by positivity))
  exact add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr hl) hmass) (by apply le_of_eq;ring)

lemma Params.mean_bound (hp : Params n N T α) (hf : Branch lam f) (hg : Band g) :
    E f (avg (N*T) g) ≤ 2*(mean g+N/α*(T-lam)) := by
  have h := hp.average hg f
  rw [hf.unit,one_pow,mul_one] at h
  have hn := hp.npos
  have ha := hp.small
  have hu : 1/2 ≤ (1-α)^3 := by linarith [cubic_bound ha hp.bound,hp.bound]
  have he := (hg.avg_test (N*T) (n+2)).pos f
  linarith only [h,mul_le_mul_of_nonneg_right hu he,mul_le_mul_of_nonneg_left (hf.defect T)
    (div_nonneg hn.le ha.le)]

def exceptional (b α : ℝ) (g : ℝ → ℝ) (x : Vec n) := ramp b α g x ^ 2 / α^2

lemma exceptional_nonneg (b α : ℝ) (g : ℝ → ℝ) (x : Vec n) : 0 ≤ exceptional b α g x :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma exceptional_lt {x : Vec n} {b : ℝ} (ha : 0 < α)
    (hx : exceptional b α g x < 1) : avg b g x < mean g+9*α := by
  rw [exceptional,div_lt_one (sq_pos_of_pos ha)] at hx
  have h : ramp b α g x < α := lt_of_pow_lt_pow_left₀ 2 ha.le hx
  linarith [show avg b g x-(mean g+8*α) ≤ ramp b α g x from le_max_left _ _]

lemma Band.exceptional_int (hg : Band g) (b : ℝ) (ha : 0 < α) (f : L2Simplex n) :
    Integrable (fun x => exceptional b α g x * f x ^ 2) (μSimplex n) := by
  simp only [exceptional,div_mul_eq_mul_div]
  exact (((hg.ramp_test ha.le b n).pow 2).ev_int f).div_const _

lemma Params.exceptional_bound (hp : Params n N T α) (hf : Branch lam f) (hg : Band g)
    (hl : lam ≤ T) (hd : T-lam ≤ 1/N^2) :
    E f (exceptional (N*T) α g) ≤ (T+1)/(N*α^4) := by
  have hn := hp.npos
  have ha := hp.small
  have h := (hp.ramp_bound hf hg hl).trans
    (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (by positivity))
  have he : E f (exceptional (N*T) α g) = E f (fun x => ramp (N*T) α g x^2)/α^2 := by
    simp only [E,exceptional,div_mul_eq_mul_div,integral_div]
  rw [he]
  field_simp at h ⊢
  linarith

end
end MaynardTaoAnalytic.Gap

