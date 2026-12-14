module

public import MaynardTaoAnalytic.WeakClass

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two obstructions to uniformity for unboundedly long weak lists. -/
open Topology
variable {n : ℕ} {q T k : ℝ}

lemma strictly_above_limit (hn : 0 < n) : log n+sieveConstant < Mk_val n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh : Mk_val (r+2)-Mk_val (r+1) < 1/(↑(r+2:ℕ):ℝ) := (Mk_increment_lt_inv r).2
  have hp : (0:ℝ) < (↑(r+1:ℕ):ℝ) := by positivity
  have hz := log_le_sub_one_of_pos (div_pos hp (add_pos hp zero_lt_one))
  rw [log_div hp.ne' (by positivity),show (↑(r+1:ℕ):ℝ)/(↑(r+1:ℕ)+1)-1 =
    -(1/(↑(r+1:ℕ)+1)) by field_simp;ring] at hz
  have hc := sieveConstant_spec.2.2 (r+2) (by omega)
  rw [show (↑(r+2:ℕ):ℝ) = (↑(r+1:ℕ):ℝ)+1 by push_cast;ring] at hc hh
  linarith

lemma class_core_le (n h : ℕ) {b : ℝ} (hb : 0 < b) :
    Mk_val n ≤ twoClassM b n h :=
  prefix_Mk_le (b:=fun _ : Fin h => b) (fun _ => hb.le)

theorem weak_norm_limit (n : ℕ) (ht : 0 < T) (hq : 0 < q) (hk : 0 < k)
    (hc : k*T ≤ Mk_val n) :
    Tendsto (fun h => twoClassM (k * weakWeight T q h) n h - Mk_val n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := Mk_val n + ε/2
  have h₀ : T < t/k := by rw [lt_div_iff₀ hk];unfold t;linarith
  have hu := (weak_decay ht hq h₀).const_mul (exp t)
  have hv := (weak_scale ht hq).1.const_mul k
  rw [mul_zero] at hu hv
  filter_upwards [hu.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity)),
    hv.eventually (Iio_mem_nhds zero_lt_one),(weak_scale ht hq).2]
    with h hu' hv' hs
  have hp := mul_pos hk hs.1
  have hz := class_threshold n h (show Mk_val n ≤ t by unfold t;linarith) hp (le_of_lt hv')
  change exp t*((h:ℝ)*exp (-(t/k)/weakWeight T q h)) < ε/2 at hu'
  rw [show -(t/k)/weakWeight T q h = -t/(k*weakWeight T q h) by ring] at hu'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (class_core_le n h hp))]
  unfold t at *
  linarith

/-- At every fixed positive core size and every positive prescribed
mass, the actual increment can be made arbitrarily small. -/
theorem fixed_mass_failure (hn : 0 < n) (hq : 0 < q) :
    ∃ b : ℕ → ℝ,Tendsto b atTop (𝓝 0) ∧
      (∀ᶠ h : ℕ in atTop,0 < b h ∧ (h:ℝ)*exp (-Mk_val n/b h) = q) ∧
      Tendsto (fun h => twoClassM (b h) n h-Mk_val n) atTop (𝓝 0) := by
  have hm : 0 < Mk_val n := by
    have h := Mk_val_mono (show 1 ≤ n from hn)
    rw [Mk_val_one] at h;linarith
  exact ⟨weakWeight (Mk_val n) q,(weak_scale hm hq).1,(weak_scale hm hq).2,
    by simpa using (weak_norm_limit n hm hq zero_lt_one (by simp))⟩

end
end MaynardTaoAnalytic.Relative

