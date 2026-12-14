module

public import MaynardTaoAnalytic.RateScales
public import MaynardTaoAnalytic.RefinedLimit

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! From local growth to the pointwise quantitative rate. -/

open Topology
def delta (i : ℕ) := Mk_val (i+1)-Mk_val i

lemma telescope_bound {a b : ℕ} {g : ℕ → ℝ} {B : ℝ}
    (hab : a ≤ b) (h : ∀ i,a ≤ i → i < b → g (i+1)-g i ≤ B) :
    g b - g a ≤ ((b-a:ℕ):ℝ)*B := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hh := ih (fun i hi h' => h i hi (by omega))
    rw [show j+1-a=j-a+1 by omega,Nat.cast_succ]
    linarith [h j hj (by omega)]

lemma local_increments {n r : ℕ} (hr : r < n) (hr' : n ≤ 2*r+1)
    (hs : ∀ i,r ≤ i → ((i:ℝ)+2)^2*(adjacentIncrement i-adjacentIncrement (i+1)) ≤ 3) :
    let N := (↑(n+1:ℕ):ℝ)
    Mk_val (n+1)-Mk_val (r+1) ≤ (↑(n-r:ℕ):ℝ) *
      (delta n + ((n-r:ℕ):ℝ)*(12/N^2)) := by
  intro N
  have hN : 0 < N := by unfold N;positivity
  have hi (i) (hri : r+1 ≤ i) (hin : i < n+1) :
      delta i ≤ delta n + ((n-r:ℕ):ℝ)*(12/N^2) := by
    have h := telescope_bound (g:=fun j => -delta j) (B:=12/N^2)
      (show i ≤ n by omega) (fun j hij _ => by
        have hj : 0 < j := by omega
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        have hm : N ≤ 2*((l:ℝ)+2) := by
          unfold N;exact_mod_cast (show n+1 ≤ 2*(l+2) by omega)
        have hz : delta (l+1) - delta (l+1+1) ≤ 3/((l:ℝ)+2)^2 := by
          rw [le_div_iff₀ (by positivity),mul_comm]
          exact hs l (by omega)
        refine le_trans (b := 3/((l:ℝ)+2)^2) (by linarith) ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [pow_le_pow_left₀ hN.le hm 2])
    have hb := mul_le_mul_of_nonneg_right
      (show (↑(n-i:ℕ):ℝ) ≤ (↑(n-r:ℕ):ℝ) by exact_mod_cast (show n-i ≤ n-r by omega))
      (show 0 ≤ 12/N^2 by positivity)
    linarith
  have h := telescope_bound (g:=Mk_val) (show r+1 ≤ n+1 by omega) hi
  rwa [Nat.add_sub_add_right] at h

open Asymptotics

private lemma rate_average {N K t e x y : ℝ} (hn : 0 < N) (hk : 0 < K) (hke : K/N ≤ e)
    (hl : y + K/N*(1-10*e) ≤ x) (hu : x-y ≤ K*(t+K*(12/N^2))) :
    1-N*t ≤ 22*e := by
  have hh : K/N*(1-10*e) ≤ K*(t+K*(12/N^2)) := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hn] at hh
  have hx : 1-10*e ≤ N*t+12*(K/N) := by
    apply le_of_mul_le_mul_left _ hk
    linarith [show K*(K*(12/N^2))*N = 12*K*(K/N) by field_simp]
  linarith

/-- An explicit form of the adjacent-increment error, for all
sufficiently large dimensions. -/
theorem increment_rate :
    ∀ᶠ n : ℕ in atTop,
      let N := (↑(n+1:ℕ):ℝ)
      0 ≤ 1-N*delta n ∧ 1-N*delta n ≤ 88000 * log (log N)/(log N)^2 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (refined_eventually 3 (by norm_num))
  have htop := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  filter_upwards [htop.eventually (eventually_ge_atTop (10^6:ℝ)),
    eventually_ge_atTop (2*J+1)] with n hL hn
  intro N
  have hn0 : 0 < N := by unfold N;positivity
  have hlog : (10^6:ℝ) ≤ log N := hL
  obtain ⟨r,hr,hr',hq,h⟩ := growth_interval n hlog (exp_log hn0).symm
  have hU := local_increments hr hr' (fun i hi => hJ i (by omega))
  have hk : 0 < ((n-r:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr)
  have h₁ := rate_average hn0 hk hq h hU
  have h₂ : delta n ≤ 1/N := Mk_val_increment_le_inv n
  rw [le_div_iff₀ hn0] at h₂
  refine ⟨by linarith,?_⟩
  unfold angleError at h₁
  exact h₁.trans_eq (by ring)

/-- Paper IV's increment rate in the standard asymptotic notation,
with the dimension as index and the conventional backward difference. -/
theorem increment_isBigO :
    (fun n : ℕ => (n:ℝ)*(Mk_val n-Mk_val (n-1))-1) =O[atTop]
      (fun n : ℕ => log (log n)/(log n)^2) := by
  refine Asymptotics.IsBigO.of_bound 88000 ?_
  refine eventually_atTop.2 ?_
  obtain ⟨J,hJ⟩ := eventually_atTop.1 increment_rate
  refine ⟨J+1,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨hp,h⟩ := hJ m (by omega)
  change ‖(↑(m+1:ℕ):ℝ)*delta m-1‖ ≤ 88000*‖log (log ((m+1:ℕ):ℝ))/(log ((m+1:ℕ):ℝ))^2‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg hp]
  rw [mul_div_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end
end MaynardTaoAnalytic.Rates
