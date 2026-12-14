module

public import MaynardTaoAnalytic.UniformUpperStep

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The relative upper estimate for arbitrary tail length. -/
open Finset Topology
variable {n h : ℕ} {b : Fin h → ℝ} {H ε : ℝ}

def Q (n : ℕ) (b : Fin h → ℝ) := ∑ i,exp (-Mk_val n/b i)
def extra (n : ℕ) (b : Fin h → ℝ) := Append.total n b-Mk_val n

lemma Q_nonneg (n : ℕ) (b : Fin h → ℝ) : 0 ≤ Q n b :=
  sum_nonneg fun _ _ => (exp_pos _).le

lemma Q_pos (n : ℕ) (b : Fin h → ℝ) (hh : 0 < h) : 0 < Q n b :=
  sum_pos (fun _ _ => exp_pos _) ⟨⟨0,hh⟩,mem_univ _⟩

lemma Q_eq (n : ℕ) (hb : ∀ i,0 < b i) :
    (∑ i,weightMass (Mk_val n) (b i)) = Q n b := by
  unfold Q;exact sum_congr rfl fun i _ => by rw [weightMass,ite_eq_left (hb i)]

lemma extra_nonneg (n : ℕ) (hb : ∀ i,0 < b i) : 0 ≤ extra n b :=
  sub_nonneg.mpr (prefix_Mk_le (fun i => (hb i).le))

lemma extra_le (hn : 1 ≤ n) (hH : 1 ≤ H) (hm : 2*H ≤ Mk_val n)
    (hb : ∀ i,0 < b i) (hbH : ∀ i,b i ≤ H) (hQ : Q n b ≤ 97) :
    extra n b ≤ 54*H*Q n b := by
  have hx := (growing_tail_small_mass hn hH hm (fun i => (hb i).le) hbH
    (by rwa [Q_eq n hb])).2
  rwa [Q_eq n hb] at hx

lemma Q_snoc (n : ℕ) (b : Fin h → ℝ) (t : ℝ) :
    Q n (Fin.snoc b t) = Q n b + exp (-Mk_val n/t) := by
  rw [Q,Fin.sum_univ_castSucc];simp [Q]

lemma extra_snoc (n : ℕ) (b : Fin h → ℝ) (t : ℝ) :
    extra n (Fin.snoc b t) = extra n b +
      (M_var_any (Fin.snoc (Append.list n b) t) - Append.total n b) := by
  unfold extra Append.total Append.list
  rw [Fin.append_snoc];ring

lemma append_factor {b m : ℝ} (hn : 1 ≤ n) (hb : 0 < b) (hm : Mk_val n ≤ m)
    (hl : m-Mk_val n ≤ ε) (hc : Mk_val n-log n ≤ sieveConstant+ε) :
    exp (3*ε)*(1/(n:ℝ))*exp (m*(1-1/b)) ≤ exp (sieveConstant+5*ε)*exp (-Mk_val n/b) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  rw [show 1/(n:ℝ) = exp (-log n) by rw [Real.exp_neg,exp_log hn0,one_div],
    ← exp_add,← exp_add,← exp_add,exp_le_exp]
  have h := div_le_div_of_nonneg_right hm hb.le
  simp only [div_eq_mul_inv] at *
  linarith

theorem relative_upper (H ε : ℝ) (hH : 2 ≤ H) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ), (∀ i,0 < b i) → (∀ i,b i ≤ H) →
      Q n b ≤ 1 → 54*H*Q n b ≤ ε → extra n b ≤ exp (sieveConstant+5*ε)*Q n b := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (upper_at_marks H ε hH hε)
  have hc := sieveConstant_spec.2.1.eventually (Iio_mem_nhds
    (by linarith : sieveConstant < sieveConstant+ε))
  filter_upwards [eventually_ge_atTop 1,Mk_val_tendsto_atTop.eventually (eventually_ge_atTop R),
    Mk_val_tendsto_atTop.eventually (eventually_ge_atTop (2*H)),hc]
    with n hn hn' hm hc' h
  induction h with
  | zero =>
    intro b hb hbH _ _
    have he : b = fun _ => 0 := funext fun i => i.elim0
    unfold extra Append.total Append.list
    rw [he,M_var_any_append_zero (fun _ => zero_le_one),M_var_any_ones];simp [Q]
  | succ h ih =>
    intro b hb hbH hQ hε'
    let v := fun i : Fin h => b i.castSucc
    let t := b (Fin.last h)
    have hv : ∀ i,0 < v i := fun i => hb _
    have hvH : ∀ i,v i ≤ H := fun i => hbH _
    have ht : 0 < t := hb _
    have he : b = Fin.snoc v t := by ext i;refine Fin.lastCases ?_ ?_ i <;> simp [v,t]
    rw [he,Q_snoc] at hQ hε'
    have hq : Q n v ≤ 1 := by linarith [exp_pos (-Mk_val n/t)]
    have hq' : 54*H*Q n v ≤ ε := by nlinarith [exp_pos (-Mk_val n/t)]
    have hlo : Mk_val n ≤ Append.total n v := prefix_Mk_le (fun i => (hv i).le)
    have hup : Append.total n v-Mk_val n ≤ ε :=
      (extra_le hn (by linarith : 1 ≤ H) hm hv hvH (by linarith)).trans hq'
    have hz := hR (Append.total n v) (hn'.trans hlo) (list_pos n hv)
      (list_le n (by linarith : 1 ≤ H) hvH)
      (prefix_mass hn hv (by rwa [Q_eq n hv])) rfl hn
      (by linarith [log_prefix hn]) (list_marks n v) ht (hbH _)
    rw [he,extra_snoc,Q_snoc,mul_add]
    exact add_le_add (ih v hv hvH hq hq') (hz.trans (append_factor hn ht hlo hup (le_of_lt hc')))

end
end MaynardTaoAnalytic.Relative

