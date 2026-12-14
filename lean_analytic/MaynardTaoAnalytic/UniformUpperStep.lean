module

public import MaynardTaoAnalytic.HeavyUpper
public import MaynardTaoAnalytic.ConsecutiveUnits

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform upper bound per added coordinate, even when there are
weights on both sides of one in the prefix. -/
open Finset Topology
variable {n h : ℕ} {b : Fin h → ℝ}

lemma units_mass {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*exp (-Mk_val n) ≤ 3 := by
  have h := sieveConstant_spec.2.2 n hn
  have hc : -1 ≤ sieveConstant := by
    linarith [sieveConstant_spec.1.1,Real.eulerMascheroniConstant_lt_two_thirds]
  have h' := Real.exp_le_exp.mpr (by linarith : log n + -Mk_val n ≤ 1)
  rw [exp_add, exp_log (by positivity)] at h'
  linarith [exp_one_lt_d9]

lemma prefix_mass (hn : 1 ≤ n) (hb : ∀ i,0 < b i) (hQ : ∑ i,weightMass (Mk_val n) (b i) ≤ 1) :
    ∑ i,weightMass (Append.total n b) (Append.list n b i) ≤ 99 := by
  have hm : Mk_val n ≤ Append.total n b := prefix_Mk_le (fun i => (hb i).le)
  refine (sum_le_sum (fun i _ => weightMass_antitone hm _)).trans ?_
  unfold Append.list
  rw [Fin.sum_univ_add]
  have h1 : weightMass (Mk_val n) 1 = exp (-Mk_val n) := by simp [weightMass]
  simp only [Fin.append_left,Fin.append_right,h1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [units_mass hn]

lemma list_pos (n : ℕ) (hb : ∀ i,0 < b i) : ∀ i,0 < Append.list n b i := by
  intro i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Append.list,hb]

lemma list_le (n : ℕ) {H : ℝ} (hH : 1 ≤ H) (hb : ∀ i,b i ≤ H) :
    ∀ i,Append.list n b i ≤ H := by
  intro i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Append.list,hb,hH]

lemma list_marks (n : ℕ) (b : Fin h → ℝ) :
    ∃ S : Finset (Fin (n+h)),S.card = n ∧ ∀ i ∈ S,Append.list n b i = 1 := by
  let S := (univ : Finset (Fin n)).map (Fin.castAddEmb h)
  refine ⟨S,by simp [S],fun i hi => ?_⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact Fin.append_left _ _ _

theorem upper_at_marks (H ε : ℝ) (hH : 2 ≤ H) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,∀ {k : ℕ} {v : Fin k → ℝ} {n : ℕ} {B : ℝ},
      (∀ i,0 < v i) → (∀ i,v i ≤ H) → (∑ i,weightMass m (v i)) ≤ 99 →
      m = M_var_any v → 1 ≤ n → log n ≤ m+1 →
      (∃ S : Finset (Fin k),S.card = n ∧ ∀ i ∈ S,v i = 1) → 0 < B → B ≤ H →
      M_var_any (Fin.snoc v B) - m ≤ exp (3*ε)*(1/(n:ℝ))*exp (m*(1-1/B)) := by
  filter_upwards [uniform_increment_upper H ε hH hε] with m hh k v n B hv hv' hQ hm hn hl hs hb hb'
  obtain ⟨S,hc,hS⟩ := hs
  cases k with
  | zero =>
    have hs : S.card ≤ 0 := by simpa using Finset.card_le_univ S
    omega
  | succ k =>
    have hn' : (0:ℝ) < n := by positivity
    have hlog : -log (1/(n:ℝ)) ≤ m+1 := by simpa [one_div,Real.log_inv] using hl
    have hcap (t : ℝ) (ht : 0 < t) :
        M_var (Fin.snoc (Fin.snoc v t) 1) ≤ M_var (Fin.snoc v t) + 1/(n:ℝ) := by
      have h := unit_extension hv S hS ht
      rw [hc] at h
      exact h.trans (add_le_add le_rfl (one_div_le_one_div_of_le hn' (by linarith)))
    have h := hh hv hv' hQ hm (by positivity : (0:ℝ) < 1/(n:ℝ)) hlog hcap hb hb'
    rw [hm] at h ⊢
    exact h

lemma log_prefix (hn : 1 ≤ n) : log n ≤ Mk_val n + 1 := by
  linarith [sieveConstant_spec.2.2 n hn,sieveConstant_spec.1.1,
    Real.eulerMascheroniConstant_lt_two_thirds]

end
end MaynardTaoAnalytic.Relative

