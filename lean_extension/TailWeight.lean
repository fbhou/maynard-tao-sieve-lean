module

public import LiftRate
public import MaynardTaoAnalytic.RelativeUpper

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An upper bound on the remote rows from the one-weight specialization
of the relative append estimate. -/
variable {n : ℕ} {B η r : ℝ}

def adjusted (B η : ℝ) (n : ℕ) := mid n/(mid n-log (2*B)+η)
def specified (n : ℕ) (r : ℝ) := M_var (Fin.snoc (units (n+3)) r)

lemma single (n : ℕ) (r : ℝ) :
    Append.list (n+3) (fun _ : Fin 1 => r) = Fin.snoc (units (n+3)) r := by
  ext i
  unfold Append.list
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last,show Fin.last (n+3) = Fin.natAdd (n+3) (0:Fin 1) by
      ext;simp,Fin.append_right]
  intro k
  rw [Fin.snoc_castSucc,show k.castSucc=Fin.castAdd 1 k by ext;simp,Fin.append_left]
  rfl

lemma one_append (he : 0 < η) :
    ∀ᶠ n in atTop,∀ r : ℝ,0 < r → r ≤ 2 →
      exp (-mid n/r) ≤ 1 → 54*2*exp (-mid n/r) ≤ η/5 →
      specified n r-mid n ≤ exp (sieveConstant+η)*exp (-mid n/r) := by
  filter_upwards [(tendsto_add_atTop_nat 3).eventually
    (relative_upper 2 (η/5) le_rfl (by positivity))] with n hn
  intro r hr hr' ha hb
  have h : Q (n+3) (fun _ : Fin 1 => r) = exp (-mid n/r) := by simp [Q,mid]
  have hx := hn (fun _ : Fin 1 => r) (fun _ => hr) (fun _ => hr')
  rw [h,Relative.extra,Append.total,single,show 5*(η/5)=η by ring] at hx
  exact hx ha hb

lemma adjusted_spec (B : ℝ) (he : 0 < η) :
    ∀ᶠ n in atTop,0 < adjusted B η n ∧ adjusted B η n ≤ 2 ∧
      mid n/adjusted B η n=mid n-log (2*B)+η := by
  filter_upwards [mid_top.eventually (eventually_gt_atTop (2*log (2*B)))] with n hn
  have hp := mid_pos n
  have hd : 0 < mid n-log (2*B)+η := by linarith only [hn,hp,he]
  rw [adjusted,div_le_iff₀ hd,div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.ne']
  exact ⟨div_pos hp hd,by linarith only [hn,he],rfl⟩

lemma exp_small (hb : 0 < B) (he : 0 < η) :
    ∀ᶠ n in atTop,exp (sieveConstant+η)*exp (-mid n/adjusted B η n) ≤ 2*B/dim n := by
  filter_upwards [adjusted_spec B he] with n hn
  rw [neg_div,hn.2.2,←exp_add,←log_le_log_iff (exp_pos _) (div_pos (by positivity) (dim_pos n)),
    log_exp,log_div (by positivity) (dim_pos n).ne']
  have h : log (dim n)+sieveConstant ≤ mid n := sieveConstant_spec.2.2 _ (by omega : 0 < n+3)
  linarith only [h]

lemma appendix (hb : 0 < B) (he : 0 < η) :
    ∀ᶠ n in atTop,(1-Ky.width B n)*specified n (adjusted B η n) ≤ mid n := by
  have hl := (tendsto_const_nhds (x:=2*B)).div_atTop dim_top
  have hp := exp_pos (sieveConstant+η)
  have hs := hl.eventually (gt_mem_nhds hp)
  have ht := (hl.const_mul (54*2)).eventually (gt_mem_nhds
    (show 54*2*0 < exp (sieveConstant+η)*(η/5) by rw [mul_zero];positivity))
  filter_upwards [large_positive hb,one_append he,adjusted_spec B he,exp_small hb he,
    hs,ht] with n s h₁ h₂ h₃ h₄ h₅
  have ha : exp (-mid n/adjusted B η n) ≤ 1 :=
    (mul_le_mul_iff_right₀ hp).mp (by rw [mul_one];exact h₃.trans h₄.le)
  have hbb : 54*2*exp (-mid n/adjusted B η n) ≤ η/5 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h₃,h₅]
  have hx := (h₁ _ h₂.1 h₂.2.1 ha hbb).trans h₃
  have hw : 2*B/dim n=Ky.width B n*mid n := by
    rw [←width_mul n B,freq,mul_assoc,mul_div_cancel_left₀ _ (dim_pos _).ne',mul_comm]
  rw [hw] at hx
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-Ky.width B n
    by linarith only [s.short]),mul_nonneg (sq_nonneg (Ky.width B n)) (mid_pos n).le]

end
end XorOpenProblems.Transition
