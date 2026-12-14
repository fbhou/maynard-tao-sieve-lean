module

public import MaynardTaoAnalytic.JoinDeficit

@[expose] public section

/-! Uniform relative deficit for clique joins. The upper estimate does
not require the adjacent-increment asymptotic. -/
namespace MaynardTaoAnalytic
open Real Filter Finset Topology
open scoped Classical
noncomputable section

private def riseError (r s : ℕ) :=
  log ((r:ℝ)+s) - log r - (Mk_val (r+s)-Mk_val r)

private lemma rise_step (k : ℕ) :
    0 ≤ log ((k:ℝ)+2) - log ((k:ℝ)+1) - adjacentIncrement k ∧
    log ((k:ℝ)+2) - log ((k:ℝ)+1) - adjacentIncrement k ≤ 1/((k:ℝ)+1)-adjacentIncrement k := by
  have hu := (Mk_increment_le_inv k).2
  have h₁ := inv_succ_le_log_ratio k
  have h₂ := log_ratio_le_inv k
  rw [log_div (by positivity) (by positivity)] at h₁ h₂
  push_cast at h₁ h₂ hu
  change adjacentIncrement k ≤ _ at hu
  constructor <;> linarith

private lemma rise_nonneg {r : ℕ} (hr : 0 < r) (s : ℕ) : 0 ≤ riseError r s := by
  induction s with
  | zero => simp [riseError]
  | succ j ih =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r+j ≠ 0 by omega)
    have hh := (rise_step k).1
    unfold adjacentIncrement at hh
    have he : (r:ℝ)+j = (k:ℝ)+1 := by exact_mod_cast hk
    unfold riseError at *
    rw [Nat.add_succ r j,hk,Nat.cast_succ j]
    rw [hk] at ih
    rw [show (r:ℝ)+((j:ℝ)+1) = (k:ℝ)+2 by linarith]
    rw [he] at ih
    linarith

private lemma rise_small (hlim : Tendsto (fun n : ℕ => ((n:ℝ)+2)*adjacentIncrement n)
      atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ s, riseError r s ≤ ε*s/r := by
  have hz : Tendsto adjacentIncrement atTop (𝓝 0) := by
    have h := hlim.div_atTop (tendsto_atTop_add_const_right _ (2:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact h.congr fun n => mul_div_cancel_left₀ _ (by positivity)
  have hl := hlim.sub hz
  rw [sub_zero] at hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds (show 1-ε < 1 by linarith)))
  filter_upwards [eventually_ge_atTop (N+1)] with r hr
  intro s
  induction s with
  | zero => simp [riseError]
  | succ j ih =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r+j ≠ 0 by omega)
    have he : (r:ℝ)+j = (k:ℝ)+1 := by exact_mod_cast hk
    have hstep : 1/((k:ℝ)+1)-adjacentIncrement k ≤ ε/r := by
      refine le_trans (b := ε/((k:ℝ)+1)) ?_ (div_le_div_of_nonneg_left hε.le
        (by exact_mod_cast (show 0 < r by omega)) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      have hk' : 0 < (k:ℝ)+1 := by positivity
      field_simp
      linarith [hN k (by omega)]
    have hh := (rise_step k).2.trans hstep
    unfold adjacentIncrement at hh
    unfold riseError at *
    rw [Nat.add_succ r j,hk,Nat.cast_succ j,show (r:ℝ)+((j:ℝ)+1) = (k:ℝ)+2 by linarith]
    rw [hk,he] at ih
    rw [mul_add,add_div,mul_one]
    linarith

variable {r s h : ℕ}

lemma halfJoin_cost (r h : ℕ) (hr : 0 < r) :
    0 ≤ M_var_any (halfJoin r h) - Mk_val r ∧
      M_var_any (halfJoin r h) - Mk_val r ≤ 3*h/(r:ℝ)^2 := by
  have hb := appended_weights_le (r := r) (b := fun _ : Fin h => (1/2:ℝ))
    (by intros; norm_num) (by intros; norm_num)
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hq : qThresh (Mk_val r) (1/2) = exp (-Mk_val r) := by norm_num [qThresh]
  simp only [hq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : exp (-sieveConstant) ≤ 3 := (exp_le_exp.mpr (show -sieveConstant ≤ 1 by
      linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds])).trans
      (by linarith [exp_one_lt_d9])
  have hl := exp_le_exp.mpr (show -Mk_val r ≤ -sieveConstant - log r by
    linarith [sieveConstant_spec.2.2 r hr])
  rw [exp_sub,exp_log (by positivity)] at hl
  calc
    _ ≤ (h:ℝ) * (3/r) / r := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl.trans
        (div_le_div_of_nonneg_right he (by positivity))) (Nat.cast_nonneg h)) (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by ring

private lemma join_main_lower (hs : 0 < s) (hh : 0 < h)
    (hb : 12*(h:ℝ) ≤ (s:ℝ)*((r:ℝ)+s)) :
    (s:ℝ)/(2*((r:ℝ)+s)) ≤ joinMain r s h := by
  let a := effectiveSize r h
  have ha : 0 < a := by unfold a effectiveSize; positivity
  have hid : a^2 = r * a + exp (-sieveConstant) * h := (effectiveSize_spec r h).2
  have hc : exp (-sieveConstant) ≤ 3 := (exp_le_exp.mpr (show -sieveConstant ≤ 1 by
      linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds])).trans
      (by linarith [exp_one_lt_d9])
  have hu : a ≤ (r:ℝ) + (s:ℝ)/2 := by
    by_contra! hn
    have hp := mul_lt_mul_of_pos_right (show (s:ℝ)/2 < a-r by linarith) ha
    linarith [mul_le_mul_of_nonneg_left (show ((r:ℝ)+s)/2 ≤ a by
      linarith [Nat.cast_nonneg (α := ℝ) r]) (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) h)]
  have hl := log_le_sub_one_of_pos (div_pos ha (show 0 < (r:ℝ)+s by positivity))
  unfold joinMain
  conv_rhs => rw [← inv_div,log_inv]
  change _ ≤ -log (a / ((r:ℝ)+s))
  refine le_trans (b := 1-a/((r:ℝ)+s)) ?_ (by linarith)
  field_simp;linarith

private lemma small_error (hs : 0 < s) (hsr : s ≤ r) (h : ℕ) :
    |joinDeficit r s h - joinMain r s h + riseError r s| ≤ 3*h/(r:ℝ)^2 := by
  have hr := hs.trans_le hsr
  have hr0 : 0 < (r:ℝ) := by positivity
  let a := effectiveSize r h
  have h₁ : (r:ℝ) ≤ a := (effectiveSize_spec r h).1
  have ha := hr0.trans_le h₁
  have hid : a^2 = r * a + exp (-sieveConstant) * h := (effectiveSize_spec r h).2
  have hc : exp (-sieveConstant) ≤ 3 := (exp_le_exp.mpr (show -sieveConstant ≤ 1 by
      linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds])).trans
      (by linarith [exp_one_lt_d9])
  have hx : log a - log r ≤ 3*h/(r:ℝ)^2 := by
    rw [← log_div ha.ne' hr0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith [sq_nonneg (a-r),mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) h)]
  have hy := log_le_log hr0 h₁
  obtain ⟨hb,hb'⟩ := halfJoin_cost r h hr
  unfold joinDeficit joinMain riseError
  rw [log_div (by positivity) ha.ne']
  unfold a at *
  rw [abs_le]
  constructor <;> linarith

private def joinRemainder (r s h : ℕ) :=
  joinDeficit r s h - joinMain r s h + if s ≤ r then riseError r s else 0

private lemma uniform_estimate (hs : 0 < s) (hh : 0 < h)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (hb : 24*(h:ℝ) ≤ ε*s*((r:ℝ)+s))
    (he' : |joinDeficit r s h - joinMain r s h| ≤ ε/4) :
    0 < joinMain r s h ∧ |joinRemainder r s h| ≤ ε * joinMain r s h := by
  have hl := join_main_lower (r := r) hs hh
    (by linarith [mul_le_of_le_one_left (by positivity : 0 ≤ (s:ℝ)*((r:ℝ)+s)) he,Nat.cast_nonneg (α:=ℝ) h])
  refine ⟨lt_of_lt_of_le (by positivity) hl, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hε.le)
  unfold joinRemainder
  split_ifs with hsr
  · have hr := hs.trans_le hsr
    have hx : (s:ℝ) ≤ r := by exact_mod_cast hsr
    refine (small_error hs hsr h).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (r:ℝ)+s by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)+s)
      (show (r:ℝ)+s ≤ 2*r by linarith) 2) (show 0 ≤ ε*s by positivity)
    field_simp
    linarith
  · rw [add_zero]
    refine he'.trans ?_
    have hx : (r:ℝ) < s := by exact_mod_cast (lt_of_not_ge hsr)
    field_simp
    linarith

variable {r s h : ℕ → ℕ}

private lemma join_bound_eventually (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hs' : ∀ n, 0 < s n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < joinMain (r n) (s n) (h n) ∧
      |joinRemainder (r n) (s n) (h n)| ≤ ε * joinMain (r n) (s n) (h n) ∧
      (s n:ℝ)/(2*((r n:ℝ)+s n)) ≤ joinMain (r n) (s n) (h n) := by
  let e := min ε 1
  have hp : 0 < e := lt_min hε zero_lt_one
  have he : e ≤ 1 := min_le_right _ _
  have hl := join_deficit_additive hh hs hd
  rw [Metric.tendsto_nhds] at hl
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hd
  filter_upwards [hl (e/4) (by positivity),ht.eventually (eventually_gt_atTop (exp 1)),
    (tendsto_log_atTop.comp ht).eventually (eventually_gt_atTop (1+24/e))] with n hn hn' hn''
  rw [Real.dist_eq,sub_zero] at hn
  let d := r n+s n
  change 1+24/e < log (d:ℝ) at hn''
  have hpos : 0 < log (d:ℝ)-1 := by linarith [show 0 < 24/e by positivity]
  have hb := join_shearer (hG n) (hi n) (hc n) (Nat.le_add_left (s n) (r n)) hn'
  have hx : 24*(h n:ℝ) ≤ e*s n*((r n:ℝ)+s n) := by
    rw [← Nat.cast_add]
    change 24*(h n:ℝ) ≤ e*s n*(d:ℝ)
    have ha : 24/(log (d:ℝ)-1) ≤ e :=
      (div_le_iff₀ hpos).mpr (by linarith [(div_lt_iff₀ hp).mp (show 24/e < log (d:ℝ)-1 by linarith)])
    calc
      _ ≤ 24*((s n:ℝ)*(d/(log (d:ℝ)-1))) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = 24/(log (d:ℝ)-1)*s n*d := by ring
      _ ≤ _ := by gcongr
  have hbnd := uniform_estimate (hs' n) (hh n) hp he hx hn.le
  refine ⟨hbnd.1,hbnd.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hbnd.1.le),?_⟩
  apply join_main_lower (hs' n) (hh n)
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ (s n:ℝ)*((r n:ℝ)+s n)) he,
    Nat.cast_nonneg (α:=ℝ) (h n)]

theorem join_relative_upper (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hs' : ∀ n, 0 < s n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < joinMain (r n) (s n) (h n) ∧
      joinDeficit (r n) (s n) (h n) / joinMain (r n) (s n) (h n) ≤ 1+ε := by
  filter_upwards [join_bound_eventually G hG hi hc hh hs hd hs' hε] with n hn
  refine ⟨hn.1,(div_le_iff₀ hn.1).mpr ?_⟩
  have hl := (abs_le.mp hn.2.1).2
  unfold joinRemainder at hl
  split at hl
  · rename_i he
    linarith [rise_nonneg ((hs' n).trans_le he) (s n)]
  · linarith

theorem join_relative_of_pointwise
    (hlim : Tendsto (fun n : ℕ => ((n:ℝ)+2)*adjacentIncrement n) atTop (𝓝 1))
    (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hs' : ∀ n, 0 < s n) :
    Tendsto (fun n => joinDeficit (r n) (s n) (h n) / joinMain (r n) (s n) (h n))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (rise_small hlim (by positivity : 0 < ε/16))
  filter_upwards [join_bound_eventually G hG hi hc hh hs hd hs' (by positivity : 0 < ε/4),
    join_relative_upper G hG hi hc hh hs hd hs' (by positivity : 0 < ε/4),
    hd.eventually (eventually_ge_atTop (2*N))] with n hn hu nd
  rw [Real.dist_eq,abs_lt]
  refine ⟨?_,by linarith [hu.2]⟩
  have hl := (abs_le.mp hn.2.1).1
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hn.1]
  have hpos := mul_pos hε hn.1
  unfold joinRemainder at hl
  split at hl
  · rename_i he
    have hr := (hs' n).trans_le he
    have hsr : (s n:ℝ) ≤ r n := by exact_mod_cast he
    have hl' : riseError (r n) (s n) ≤ ε/4*joinMain (r n) (s n) (h n) := by
      refine (hN (r n) (by omega) (s n)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.2.2 (by positivity : 0 ≤ ε/4))
      have hs0 := hs' n
      field_simp
      linarith
    linarith
  · linarith

end
end MaynardTaoAnalytic
