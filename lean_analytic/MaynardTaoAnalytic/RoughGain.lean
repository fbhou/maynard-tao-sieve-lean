module

public import MaynardTaoAnalytic.WeightSlope

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A rough bound uniform on a bounded interval of comparison weights.
It is only logarithmic in the endpoint of the interval. -/
open Set Finset Topology
variable {n : ℕ} {a : Fin (n+1) → ℝ} {K B m d : ℝ}

lemma single_append {n : ℕ} (v : Fin n → ℝ) (b : ℝ) :
    Fin.append v (fun _ : Fin 1 => b) = Fin.snoc v b := by
  let z := fun _ : Fin 0 => (0:ℝ)
  have he : (fun _ : Fin 1 => b) = Fin.snoc z b := by
    ext i;refine Fin.lastCases ?_ (fun j => j.elim0) i;rw [Fin.snoc_last]
  have hz : Fin.append v z = v := by
    ext i;exact Fin.append_left v z i
  rw [he,Fin.append_snoc,hz]

lemma rough_increment (ha : ∀ i,0 < a i) (hm : m = M_var a)
    (hk : 0 < K) (ht : 2*K ≤ m) (hk' : ∀ i,a i ≤ K)
    (hQ : ∑ i,weightMass m (a i) ≤ 99) (hb : 0 < B) (hb' : B ≤ K) :
    inc a B ≤ 54*K*exp (-m/B) := by
  have he : (∑ _ : Fin 1,weightMass m B) = exp (-m/B) := by
    rw [Fin.sum_univ_one,weightMass,ite_eq_left hb]
  have hx : exp (-m/B) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
  have h := (bounded_append_cost (u:=a) (b:=fun _ : Fin 1 => B) hk ht
    (show m ≤ M_var_any a from hm.le) (fun i => (ha i).le) hk' (fun _ => hb.le) (fun _ => hb')
    (by rw [he];linarith)).2
  rw [single_append,he] at h
  exact h

lemma rough_gain (ha : ∀ i,0 < a i) (hm : m = M_var a) (hd : 0 < d) (hN : -log d ≤ m+1)
    (hb : 0 < B) (hk : 0 < K) (h : inc a B ≤ 54*K*exp (-m/B)) :
    logGain a d B ≤ 1+log (54*K) := by
  have h₁ := log_le_log (inc_pos ha hb) h
  rw [Real.log_mul (by positivity) (exp_pos _).ne',log_exp] at h₁
  rw [logGain,← hm,Real.log_div (inc_pos ha hb).ne' hd.ne']
  simp only [div_eq_mul_inv] at *
  linarith

lemma cutoff_large {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ K : ℝ,H ≤ K ∧ H*((1+log (54*K))/K) ≤ ε := by
  have hl : Tendsto (fun k : ℝ => log k/k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun k : ℝ => (1+log 54)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop H).and
    (((hc.add hl).const_mul H).eventually (Iio_mem_nhds (by linarith : H*(0+0) < ε)))).exists
  change H*((1+log 54)/K + log K/K) < ε at h
  refine ⟨K,hK,?_⟩
  rw [log_mul (by norm_num) (hH.trans_le hK).ne',← add_assoc,add_div]
  exact h.le

lemma upper_scale {K η ε : ℝ} (hk : 0 < K) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, 2*K ≤ m ∧ 1 ≤ m ∧ 54*K*exp (-m/K) ≤ min ε η ∧
      log (η⁻¹) ≤ m/2 ∧ 1+log (54*K) ≤ m*η/K := by
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((show Tendsto (fun z : ℝ => z) atTop atTop from tendsto_id).atTop_div_const hk)
  have hz : Tendsto (fun m : ℝ => 54*K*exp (-m/K)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_div,mul_zero] using hv.const_mul (54*K)
  filter_upwards [eventually_ge_atTop (2*K),eventually_ge_atTop (1:ℝ),
    hz.eventually (Iio_mem_nhds (lt_min hε hη)),eventually_ge_atTop (2*log (η⁻¹)),
    eventually_ge_atTop ((1+log (54*K))*K/η)] with m hm hm' hd h₁ h₂
  refine ⟨hm,hm',le_of_lt hd,by linarith,?_⟩
  rw [le_div_iff₀ hk]
  exact (div_le_iff₀ hη).mp h₂

end
end MaynardTaoAnalytic.Relative

