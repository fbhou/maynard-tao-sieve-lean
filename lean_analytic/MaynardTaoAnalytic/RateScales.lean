module

public import MaynardTaoAnalytic.LocalGrowth

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Numerical and integer choices for the local variational argument.
The threshold is explicit and is chosen for transparency. -/
variable {L N : ℝ}

lemma log_small (h : (10^6:ℝ) ≤ L) : 1 ≤ log L ∧ 7*log L ≤ L/4 := by
  have hl : 0 < L := by linarith
  constructor
  · exact (le_log_iff_exp_le hl).mpr (by linarith [exp_one_lt_d9])
  have he := log_le_sub_one_of_pos (show (0:ℝ) < L/1000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at he
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)]

theorem large_zone (hl : (10^6:ℝ) ≤ L) : Zone L := by
  have hp : 0 < L := by linarith
  obtain ⟨_,hlog⟩ := log_small hl
  refine ⟨by linarith,?_,?_,?_,?_⟩
  · rw [← log_le_iff_le_exp (by positivity),log_pow];norm_num;linarith
  · unfold shortLog longLog;linarith
  · rw [cutoffFrac,logs_add,le_div_iff₀ (by positivity)]
    unfold shortLog longLog;linarith
  · rw [angleError,div_le_iff₀ (by positivity)]
    nlinarith

lemma large_cost (hl : (10^6:ℝ) ≤ L) :
    chainLoss ⌈L⌉₊ L ≤ 1/(16*L^3) ∧ chainLoss ⌈L⌉₊ L ≤ (1/L^2)^2 ∧
    5/((⌈L⌉₊:ℝ)^2+1) ≤ angleError L ∧ 2/L^2 ≤ angleError L := by
  have hp : 0 < L := by linarith
  have hc := Nat.ceil_lt_add_one hp.le
  have hu : chainLoss ⌈L⌉₊ L ≤ 4/L^7 := by
    unfold chainLoss width;field_simp;linarith
  have h₁ : 4/L^7 ≤ 1/(16*L^3) := by
    field_simp
    linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 10^6 by norm_num) hl 4]
  have h₂ : 4/L^7 ≤ (1/L^2)^2 := by
    field_simp
    linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 10^6 by norm_num) hl 3]
  have h₃ : 5/L^2 ≤ angleError L := by
    rw [angleError,div_le_div_iff_of_pos_right (by positivity)]
    linarith [(log_small hl).1]
  refine ⟨hu.trans h₁,hu.trans h₂,le_trans ?_ h₃,le_trans ?_ h₃⟩
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((pow_le_pow_left₀ hp.le (Nat.le_ceil _) _).trans (by linarith))
  · exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

lemma ceiling_ratio (hl : (10^6:ℝ) ≤ L) (hn : N = exp L) :
    let K := ⌈N/L^2⌉₊
    1/L^2 ≤ (K:ℝ)/N ∧ (K:ℝ)/N ≤ 2/L^2 ∧ 2*(K:ℝ) ≤ N ∧
    (⌈L⌉₊:ℝ)+1 ≤ N/2 := by
  intro K
  have hN : 0 < N := hn.symm ▸ exp_pos _
  have hp : 0 < L := by linarith
  have hb : L^2 ≤ N := (pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 2 ≤ 7 by decide)).trans
    ((large_zone hl).2.1.trans_eq hn.symm)
  have h₁ : N/L^2 ≤ K := Nat.le_ceil _
  have h₂ : (K:ℝ) ≤ 2*(N/L^2) := by
    have h := (one_le_div (show 0 < L^2 by positivity)).mpr hb
    linarith [show (K:ℝ) < N/L^2+1 from Nat.ceil_lt_add_one (by positivity)]
  have h₃ : (K:ℝ)/N ≤ 2/L^2 := by
    rw [div_le_iff₀ hN]
    exact h₂.trans_eq (by ring)
  refine ⟨?_,h₃,?_,?_⟩
  · rw [le_div_iff₀ hN];exact le_trans (le_of_eq (by ring)) h₁
  · have h₄ : 2/L^2 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith [(div_le_iff₀ hN).mp (h₃.trans h₄)]
  · nlinarith [Nat.ceil_lt_add_one hp.le]

theorem growth_interval (n : ℕ) (hl : (10^6:ℝ) ≤ L) (hn : ((n+1:ℕ):ℝ) = exp L) :
    ∃ r : ℕ, r < n ∧ n ≤ 2*r+1 ∧
      ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ) ≤ angleError L ∧
      Mk_val (r+1) + ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ)*(1-10*angleError L) ≤ Mk_val (n+1) := by
  let N := ((n+1:ℕ):ℝ)
  let K := ⌈N/L^2⌉₊
  let r := n-K
  have hN : 0 < N := by unfold N;positivity
  have hp : 0 < L := by linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ceiling_ratio hl hn
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK' : 2*K ≤ n+1 := by exact_mod_cast h₃
  have hW : 2*(⌈L⌉₊+1) ≤ n+1 := by
    have hx : 2*((⌈L⌉₊:ℝ)+1) ≤ N := by unfold N;linarith
    unfold N at hx
    exact_mod_cast hx
  have hr : r < n := by unfold r;omega
  have he : n-r=K := by unfold r;omega
  have hw : 2 ≤ ⌈L⌉₊ := by
    have h : 2 ≤ (⌈L⌉₊:ℝ) := by linarith [Nat.le_ceil L]
    exact_mod_cast h
  have hwr : ⌈L⌉₊ ≤ r := by unfold r;omega
  have hbase : L-2 ≤ Mk_val (r+1) := by
    have hlow : N ≤ 2*((r+1:ℕ):ℝ) := by
      unfold N;exact_mod_cast (show n+1 ≤ 2*(r+1) by unfold r;omega)
    have h := log_le_log hN hlow
    change N = _ at hn
    rw [hn,log_exp,log_mul (by norm_num) (by positivity)] at h
    linarith [sieveConstant_spec.2.2 (r+1) (by omega),sieveConstant_spec.1.1,
      eulerMascheroniConstant_lt_two_thirds,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨hD,hD',he',he''⟩ := large_cost hl
  have hq : ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ) ≤ angleError L := by rw [he];exact h₂.trans he''
  have hb : chainLoss ⌈L⌉₊ L ≤ ((n-r:ℕ):ℝ)/((n+1:ℕ):ℝ)*angleError L := by
    rw [he]
    refine hD'.trans ?_
    rw [sq (1/L^2)]
    exact mul_le_mul h₁ ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (sq_nonneg L)).trans he'') (by positivity) (by positivity)
  exact ⟨r,hr,by unfold r;omega,hq,
    local_comparison (large_zone hl) hn.le hw hwr hr hbase hD he' hq hb⟩

end
end MaynardTaoAnalytic.Rates
