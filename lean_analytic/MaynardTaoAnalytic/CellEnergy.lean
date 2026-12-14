module

public import MaynardTaoAnalytic.CellFiber

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Energy deficit summed over threshold cells. -/
variable {n : ℕ} {N T k : ℝ} {F : Vec (n+1) → ℝ}

def bill (N T k : ℝ) (x : Vec n) :=
  let d := k/(N*T)
  (∑ i,low i N T d x) + highCost d x / (1-log (1+k)/T) - T

lemma bill_int (hf : Trial F) (hn : 0 < N) (ht : 0 < T) (hk : 0 < k) :
    Integrable (fun x => bill N T k x * F x^2) volume := by
  let d := k/(N*T)
  simp only [bill,sub_mul,add_mul,Finset.sum_mul,div_mul_eq_mul_div]
  exact ((integrable_finsetSum _ fun i _ => hf.low_int hn ht i d).add
    ((high_cost_int hf (show 0 ≤ d by unfold d; positivity)).div_const _)).sub
      (hf.sq.const_mul _)

theorem cell_energy (hf : Trial F) (hn : 0 < N) (ht : 0 < T) (hk : 0 < k)
    (hl : log (1+k)/T < 1) :
    (∑ i,energy i F) - T*(∫ x,F x^2) + 1/N*(∑ i,residue i N T (k/(N*T)) F) ≤
      ∫ x,bill N T k x * F x^2 := by
  let d := k/(N*T)
  let a := 1-log (1+k)/T
  have ha : 0 < a := sub_pos.mpr hl
  have hd : 0 ≤ d := by unfold d;positivity
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fiber_estimate hf hn ht hk hl i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div] at h
  have hLow (i) (_ : i ∈ Finset.univ) := hf.low_int hn ht i d
  have hL := integrable_finsetSum _ hLow
  have hH := high_cost_int hf hd
  have hB : Integrable (fun x => (∑ i,low i N T d x * F x^2) + (highCost d x*F x^2)/a) volume :=
    hL.add (hH.div_const a)
  have he : (∫ x,bill N T k x * F x^2) =
      (∑ i,∫ x,low i N T d x * F x^2) + (∫ x,highCost d x * F x^2)/a - T*(∫ x,F x^2) := by
    change (∫ x, ((∑ i, low i N T d x) + highCost d x/a-T)*F x^2) = _
    simp only [sub_mul,add_mul,Finset.sum_mul,div_mul_eq_mul_div]
    rw [integral_sub hB (hf.sq.const_mul T),integral_add hL (hH.div_const a),integral_div,
      integral_finsetSum _ hLow,integral_const_mul]
  rw [he]
  have hhigh := div_le_div_of_nonneg_right (high_energy_bound hf hd) ha.le
  unfold d a at *
  linarith

def ratio (N k : ℝ) (m : ℕ) := (1+k)*m/N

lemma rest_range {x : Vec n} (hx : x ∈ simplex n) {d : ℝ} (hd : 0 ≤ d) :
    1 - (n:ℝ)*d ≤ rest (high d x) 1 d x ∧ rest (high d x) 1 d x ≤ 1 := by
  let S := high d x
  have hl : (∑ i ∈ Sᶜ, x i) ≤ ∑ _i ∈ Sᶜ, d :=
    Finset.sum_le_sum fun i hi => le_of_not_gt
      (fun h => Finset.mem_compl.mp hi ((high_mem _ _ _).mpr h))
  have hh := Finset.sum_add_sum_compl S x
  have hc : (S.card:ℝ)+Sᶜ.card = n := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin n)
  have hz : 0 ≤ ∑ i ∈ Sᶜ,x i := Finset.sum_nonneg fun i _ => hx.1 i
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  change 1 - (n:ℝ)*d ≤ rest S 1 d x ∧ rest S 1 d x ≤ 1
  unfold rest;rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  constructor <;> linarith [congrArg (· * d) hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hd]

lemma bill_formula (hn : N = (n:ℝ)) (hn0 : 0 < N) (ht : 0 < T)
    (hl : log (1+k)/T < 1) (x : Vec n) :
    let d := k/(N*T)
    let m := (high d x).card
    bill N T k x = 1-ratio N k m +
      (Mk_val m - T + log (1+k)) * rest (high d x) 1 d x / (1-log (1+k)/T) := by
  intro d m
  let S := high d x
  have hl₁ : ∑ i,low i N T d x = (N-m)/N+T*(∑ i ∈ Sᶜ,x i) := by
    have he : ∀ i, low i N T d x = if i ∈ Sᶜ then 1/N+T*x i else 0 := by
      intro i;simp [low,S,high_mem,weight]
    simp_rw [he,← Finset.sum_filter]
    have hc : (Sᶜ.card:ℝ)+(m:ℝ) = N := by
      rw [hn,add_comm];exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin n)
    rw [show Finset.univ.filter (· ∈ Sᶜ) = Sᶜ by ext;simp,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,show (Sᶜ.card:ℝ) = N-m by linarith]
    ring
  have hr : rest S 1 d x = 1-(∑ i ∈ Sᶜ,x i)-m*d := by
    rw [rest,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold m S;linarith [Finset.sum_add_sum_compl (high d x) x]
  have he : (Mk_val m - T + log (1+k))*rest S 1 d x/(1-log (1+k)/T) =
      Mk_val m * rest S 1 d x/(1-log (1+k)/T)-T*rest S 1 d x := by
    have hp := sub_pos.mpr hl
    rw [div_eq_iff hp.ne',sub_mul,div_mul_cancel₀ _ hp.ne']
    field_simp;ring
  change (∑ i,low i N T d x)+Mk_val m * rest S 1 d x/(1-log (1+k)/T)-T =
    1-ratio N k m + (Mk_val m - T + log (1+k))*rest S 1 d x/(1-log (1+k)/T)
  rw [hl₁,he,hr,ratio]
  unfold d
  field_simp;ring

end
end MaynardTaoAnalytic.Empirical
