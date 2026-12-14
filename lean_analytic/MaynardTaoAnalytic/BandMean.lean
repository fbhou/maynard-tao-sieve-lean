module

public import MaynardTaoAnalytic.BandTest

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An upper density estimate with a linear energy error. -/
open Moments Finset

structure Params (n : ℕ) (N T α : ℝ) : Prop where
  dim : N = (↑(n+2:ℕ):ℝ)
  top : T = Mk_val (n+2)
  pos : 0 < T
  small : 0 < α
  bound : α ≤ 1/10
  inc : 1-α ≤ N*(T-Mk_val (n+1))
  ratio : (1-α)*T ≤ Mk_val (n+1)

variable {n : ℕ} {N T α b : ℝ} {g : ℝ → ℝ}

lemma Params.npos (hp : Params n N T α) : 0 < N := by rw [hp.dim];positivity
lemma Params.bpos (hp : Params n N T α) : 0 < N*T := mul_pos hp.npos hp.pos
lemma Params.taper_step (hp : Params n N T α) :
    (1-α)/N ≤ T-Mk_val (n+1) := by
  rw [div_le_iff₀ hp.npos,mul_comm];exact hp.inc

lemma Params.coordinate (hp : Params n N T α) (hg : Band g)
    (i : Fin (n+2)) (f : L2Simplex (n+2)) :
    (1-α)^3 * E f (sample (N*T) i g) ≤
      N/T * (mean g * J_func i f) + N/α * defect T f := by
  let a := (1-α)/N
  let h := hg.probe hp.bpos i
  let z := h.act f
  have hn := hp.npos
  have ht := hp.pos
  have ha := hp.small
  have hl := hp.bound
  have ha0 : 0 < a := div_pos (by linarith) hn
  have hd := residual_ineq hp.top ha i f z
    (omit_le hp.top i h (fun _ hji => sample_fixed hji _ _) f)
  have h₁ := hg.probe_lower hp.bpos i (m:=Mk_val (n+1)) rfl hp.taper_step
    (show (1-α)/N*(N*T) ≤ Mk_val (n+1) by rw [← mul_assoc,div_mul_cancel₀ _ hn.ne'];exact hp.ratio) f
  have h₂ := hg.pair_cap hp.bpos i f (A_op i f) a
  have h₃ := (le_div_iff₀ hp.bpos).mpr ((mul_comm _ _).le.trans (hg.line_cap hp.bpos i f))
  have hz : (1-α)*a^2*E f (sample (N*T) i g) ≤
      (mean g * J_func i f)/(N*T) + a * (defect T f/α) := by
    have h₁' : a*E f (sample (N*T) i g) ≤ omitForm T i z f := h₁
    have h₂' : 2*a*⟪z,A_op i f⟫ ≤ a^2*E f (sample (N*T) i g) +
        E (A_op i f) (fun x => sample (N*T) i g x * taper (N*T) i x^2) := h₂
    linarith only [h₂',h₃,mul_le_mul_of_nonneg_left hd ha0.le,
      mul_le_mul_of_nonneg_left h₁' (mul_nonneg ha0.le (by linarith : 0 ≤ 2-α))]
  have hax : a ≤ 1/N := div_le_div_of_nonneg_right (by linarith) hn.le
  have he := hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hax
    (div_nonneg (defect_nonneg hp.top f) ha.le)))
  unfold a at he
  calc
    _ = N^2*((1-α)*((1-α)/N)^2*E f (sample (N*T) i g)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (sq_nonneg N)).trans_eq (by field_simp)

def avg (b : ℝ) (g : ℝ → ℝ) (x : Vec n) := (∑ i,sample b i g x)/(n:ℝ)

lemma Band.avg_test (hg : Band g) (b : ℝ) (n : ℕ) : Test (avg (n:=n) b g) := by
  constructor
  · exact (Finset.measurable_fun_sum _ (fun i _ => (hg.sample_test b i).meas)).div_const _
  intro x hx
  have hu (i) := (hg.sample_test b i).range x hx
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (hu i).1) (Nat.cast_nonneg _)
  · exact div_le_one_of_le₀ ((sum_le_sum (fun i _ => (hu i).2)).trans_eq (by simp))
      (Nat.cast_nonneg _)

lemma Band.avg_eq (hg : Band g) (b : ℝ) (f : L2Simplex n) :
    E f (avg b g) = (∑ i,E f (sample b i g))/(n:ℝ) := by
  simp only [E,avg,div_mul_eq_mul_div,Finset.sum_mul,integral_div]
  rw [integral_finsetSum _ (fun i _ => (hg.sample_test b i).ev_int f)]

theorem Params.average (hp : Params n N T α) (hg : Band g) (f : L2Simplex (n+2)) :
    (1-α)^3*E f (avg (N*T) g) ≤ mean g * ‖f‖^2 + N/α * defect T f := by
  have h := sum_le_sum (s:=univ) fun i _ => hp.coordinate hg i f
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← hp.dim] at h
  have hz := inner_A_u_le_M_var (units (n+2)) f
  change ⟪f,A_u (units (n+2)) f⟫ ≤ Mk_val (n+2)*‖f‖^2 at hz
  rw [← hp.top,inner_A_u_self] at hz
  simp only [units,one_mul] at hz
  have hne := hp.npos
  have hT := hp.pos
  rw [hg.avg_eq,← hp.dim,← mul_div_assoc,div_le_iff₀ hne]
  have h₁ := mul_le_mul_of_nonneg_left hz (hg.mean_pos)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ N/T by positivity)
  rw [show N/T * (mean g * (T*‖f‖^2)) = N*(mean g * ‖f‖^2) by field_simp] at h₂
  linarith

end
end MaynardTaoAnalytic.Gap

