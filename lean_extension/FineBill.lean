module

public import FineCost
public import MaynardTaoAnalytic.CellPenalty

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Completion of the square before averaging over the count.
The crude count penalty suffices away from the typical cells. -/
variable {ε k y a z T : ℝ}

lemma fine_scalar (ht : 0 < T) (ha : 8/9 ≤ a) (ha' : a ≤ 2)
    (he : 0 < ε) (hy : 0 < y)
    (hw : T*(1-a)^2 ≤ ε/2) (hz : T*(z-log y) ≤ ε/4) :
    T*(1-y+z*a) ≤ ε := by
  have hp : 0 < a := by linarith only [ha]
  linarith only [mul_le_mul_of_nonneg_left (deform hp hy) ht.le,hw,
    mul_le_mul_of_nonneg_left hz hp.le,mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ ε/4)]

lemma fine_radius (hk : 0 < k) (hT : 0 < T)
    (h₀ : k/T ≤ 1/9) (h₁ : 4*k^2/T ≤ ε/2)
    {R : ℝ} (hr : 1-k/T ≤ R) (hr' : R ≤ 1) :
    let a := R / (1-log (1+k)/T)
    8/9 ≤ a ∧ a ≤ 2 ∧ T*(1-a)^2 ≤ ε/2 := by
  intro a
  obtain ⟨h,h',hh⟩ := radius_penalty hk hT h₀ le_rfl hr hr'
  have h₂ : |1-a| ≤ 2*(k/T) := (mul_le_mul_iff_left₀
    (show 0 < 1+k by positivity)).mp hh
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) hT.le
  rw [sq_abs,show T*(2*(k/T))^2=4*k^2/T by field_simp;ring] at h₃
  exact ⟨h,h',h₃.trans h₁⟩

lemma fine_bill (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n in atTop,log (1+k)/mid n < 1 ∧ ∀ x ∈ simplex (n+3),
      mid n*Empirical.bill (dim n) (mid n) k x ≤ ε := by
  let δ := 1/(60*(1+k)^2)
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by positivity : 0 < 60*(1+k)^2)]
    nlinarith
  have ha := (tendsto_add_atTop_nat 1).eventually (bill_penalty hk hd hd')
  filter_upwards [ha,relative_count hk (by positivity : 0 < ε/4),
    ((tendsto_const_nhds (x:=k)).div_atTop mid_top).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/9)),
    ((tendsto_const_nhds (x:=4*k^2)).div_atTop mid_top).eventually
      (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn hlog h₀ h₁
  have hp := dim_pos n
  have ht := mid_pos n
  have hl : log (1+k)/mid n < 1 := hn.1
  refine ⟨hl,fun x hx => ?_⟩
  let d := k/(dim n*mid n)
  let y := ratio (dim n) k (high d x).card
  rcases le_total y (1/2) with hy|hy
  · have h : Empirical.bill (dim n) (mid n) k x+(1/3)*((1-y)/(1+k))^2 ≤ 5*δ := hn.2 x hx
    have h' : 5*δ ≤ (1/3)*((1-y)/(1+k))^2 := by
      unfold δ
      have h₁ : (1/2:ℝ)^2 ≤ (1-y)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
      field_simp
      linarith only [h₁]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith only [h,h'])).trans he.le
  obtain ⟨hr,hr'⟩ := rest_range hx (show 0 ≤ d by unfold d;positivity)
  rw [show (↑(n+3:ℕ):ℝ)*d = k/mid n from show dim n*d = _ by unfold d;field_simp] at hr
  have hh := fine_radius hk ht h₀.le h₁.le hr hr'
  rw [bill_formula (N:=dim n) (n:=n+3) rfl hp ht hl,mul_div_assoc]
  exact fine_scalar ht hh.1 hh.2.1 he (lt_of_lt_of_le (by norm_num) hy) hh.2.2 (hlog _ hy)

end
end XorOpenProblems.Transition
