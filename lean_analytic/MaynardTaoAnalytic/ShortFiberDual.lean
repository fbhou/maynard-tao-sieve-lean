module

public import MaynardTaoAnalytic.EigenLocalization
public import MaynardTaoAnalytic.CriticalMass

@[expose] public section

/-! Short-coordinate marginals. Duality against the whole fiber average
avoids estimating the distribution of very short fibers. -/
namespace MaynardTaoAnalytic.ShortFiber
open Real Set Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

variable {n : ℕ} {δ T N : ℝ}

def cut (δ x : ℝ) := if x ≤ δ then (1:ℝ) else 0
def invTail (δ x : ℝ) := if δ < x then δ/x else 0

lemma cut_meas (δ : ℝ) : Measurable (cut δ) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const
lemma cut_le (δ : ℝ) (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : |cut δ x| ≤ 1 := by
  unfold cut; split <;> norm_num

lemma inv_meas (δ : ℝ) : Measurable (invTail δ) :=
  Measurable.ite measurableSet_Ioi (measurable_const.div measurable_id) measurable_const
lemma inv_le (hd : 0 < δ) (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : |invTail δ x| ≤ 1 := by
  unfold invTail; split_ifs with h
  · rw [abs_of_pos (div_pos hd (hd.trans h)),div_le_one (hd.trans h)]
    exact h.le
  · norm_num

def short (i : Fin (n+1)) (δ : ℝ) := mulAxis i (cut δ) (cut_meas δ) (cut_le δ)
def tail (i : Fin (n+1)) (hd : 0 < δ) := mulAxis i (invTail δ) (inv_meas δ) (inv_le hd)

lemma short_ae (i : Fin (n+1)) (δ : ℝ) (f : L2Simplex (n+1)) :
    (short i δ f : (Fin (n+1) → ℝ) → ℝ) =ᵐ[μSimplex (n+1)] fun x => cut δ (x i)*f x :=
  MemLp.coeFn_toLp (axis_memLp i _ (cut_meas δ) (cut_le δ) f)

lemma tail_ae (i : Fin (n+1)) (hd : 0 < δ) (f : L2Simplex (n+1)) :
    (tail i hd f : (Fin (n+1) → ℝ) → ℝ) =ᵐ[μSimplex (n+1)] fun x => invTail δ (x i)*f x :=
  MemLp.coeFn_toLp (axis_memLp i _ (inv_meas δ) (inv_le hd) f)

lemma invTail_integral {L : ℝ} (hL : 0 ≤ L) (hT : 0 < T) (hN : 42 ≤ log N)
    (hN0 : 0 < N) (hd : δ = exp 42 / (N*T)) :
    (∫ t in Icc 0 L, invTail δ t) ≤ δ * (log N - 42 + T*L) := by
  have hp : 0 < δ := hd.symm ▸ by positivity
  have he : (∫ t in Icc 0 L, invTail δ t) = ∫ t in Ioc δ L, δ/t := by
    have hh : invTail δ = (Ioi δ).indicator (fun t => δ/t) := by
      ext t; simp [invTail,indicator]
    rw [hh,setIntegral_indicator measurableSet_Ioi]
    have heq : Icc (0:ℝ) L ∩ Ioi δ = Ioc δ L := by
      ext x; simp only [Set.mem_inter_iff,mem_Icc,mem_Ioi,mem_Ioc]; constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨(hp.trans h.1).le,h.2⟩,h.1⟩
    rw [heq]
  rw [he]
  rcases le_or_gt L δ with h | h
  · rw [Ioc_eq_empty_of_le h,setIntegral_empty]
    exact mul_nonneg hp.le (add_nonneg (by linarith) (mul_nonneg hT.le hL))
  have hl := hp.trans h
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul,← intervalIntegral.integral_of_le h.le,integral_inv_of_pos hp hl]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [hd,log_div hl.ne' (by positivity),log_div (exp_pos _).ne' (by positivity),
    log_exp,log_mul hN0.ne' hT.ne']
  have hx := Real.log_le_sub_one_of_pos (mul_pos hT hl)
  rw [log_mul hT.ne' hl.ne'] at hx
  linarith

private lemma integral_axis {a : ℝ → ℝ} {F : (Fin (n+1) → ℝ) → ℝ}
    (i : Fin (n+1)) (x : Fin (n+1) → ℝ) (hx : x ∈ simplex (n+1)) :
    A_raw i (fun z => a (z i) * A_raw i F z) x =
      (∫ t in Icc 0 (1-∑ j, x (i.succAbove j)), a t) * A_raw i F x := by
  let y : Fin n → ℝ := fun j => x (i.succAbove j)
  have hy : y ∈ simplex n := by
    have hs := Fin.sum_univ_succAbove x i
    refine ⟨fun j => hx.1 _,?_⟩
    unfold y; linarith [hx.1 i,hx.2]
  rw [← integral_indicator measurableSet_Icc,← integral_mul_const]
  unfold A_raw T_op
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have hiff : i.insertNth t y ∈ simplex (n+1) ↔ t ∈ Icc 0 (1-∑ j, y j) := by
    rw [mem_simplex_insertNth]; exact and_iff_right hy
  change onSimplex (n+1) (fun z => a (z i) * A_raw i F z) (i.insertNth t y) =
    (Icc 0 (1-∑ j, y j)).indicator a t * A_raw i F x
  by_cases ht : t ∈ Icc 0 (1-∑ j, y j)
  · rw [onSimplex,indicator_of_mem (hiff.mpr ht),indicator_of_mem ht]
    simp only [A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove];rfl
  · rw [onSimplex,indicator_of_notMem (mt hiff.mp ht),indicator_of_notMem ht,zero_mul]

lemma tail_fiber (hT : 0 < T) (hN : 42 ≤ log N) (hN0 : 0 < N)
    (hd : δ = exp 42 / (N*T)) (hp : 0 < δ) (i : Fin (n+1))
    (f : L2Simplex (n+1)) (hf : 0 ≤ᵐ[μSimplex (n+1)] (f : (Fin (n+1) → ℝ) → ℝ)) :
    ⟪tail i hp (A_op i f),A_op i f⟫ ≤ δ * ((log N-42)*J_func i f + T*‖A_op i f‖^2) := by
  let g := A_op i f
  have hs : ⟪A_op i (tail i hp g),f⟫ = ⟪tail i hp g,g⟫ := A_op_isSymmetric i _ _
  have ht : ⟪A_op i g,f⟫ = ‖g‖^2 := by
    rw [← real_inner_self_eq_norm_sq]; exact A_op_isSymmetric i _ _
  have hu : J_func i f = ⟪g,f⟫ := by rw [real_inner_comm,inner_A_op_self]
  change ⟪tail i hp g,g⟫ ≤ δ * ((log N-42)*J_func i f + T*‖g‖^2)
  rw [← hs,hu,← ht,← real_inner_smul_left,← real_inner_smul_left,← inner_add_left,
    ← real_inner_smul_left,L2.inner_def,L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  have hraw := A_op_ae_eq i f
  have htail : (tail i hp g : (Fin (n+1) → ℝ) → ℝ) =ᵐ[μSimplex (n+1)]
      fun x => invTail δ (x i) * A_raw i f x := by
    filter_upwards [tail_ae i hp g,hraw] with x h₁ h₂
    change g x = _ at h₂
    rw [h₁,h₂]
  filter_upwards [ae_restrict_mem (simplex_measurableSet (n+1)),hf,A_op_nonneg_of_nonneg i hf,
    A_op_ae_eq i (tail i hp g),A_raw_ae_congr i htail,hraw,
    Lp.coeFn_smul δ ((log N-42) • g + T • A_op i g), Lp.coeFn_add ((log N-42) • g) (T • A_op i g),
    Lp.coeFn_smul (log N-42) g,Lp.coeFn_smul T (A_op i g),A_op_ae_eq i g,A_raw_ae_congr i hraw]
    with x hx hfx hg h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [Real.inner_apply,h₁,h₂,h₄,Pi.smul_apply,h₅,Pi.add_apply,h₆,h₇,smul_eq_mul,h₈]
  change A_raw i g x = _ at h₉
  change g x = _ at h₃
  let L := 1-∑ j, x (i.succAbove j)
  have hl : 0 ≤ L := by unfold L;linarith [Fin.sum_univ_succAbove x i,hx.1 i,hx.2]
  have h1 : A_raw i (A_raw i f) x = L * A_raw i f x := by
    have h := integral_axis (a := fun _ => 1) (F := f) i x hx
    simp only [one_mul,setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,
      smul_eq_mul,mul_one] at h
    rw [ENNReal.toReal_ofReal hl] at h
    exact h
  rw [h₉,h1,h₃,integral_axis i x hx]
  change 0 ≤ g x at hg
  rw [h₃] at hg
  apply mul_le_mul_of_nonneg_right _ hfx
  exact (mul_le_mul_of_nonneg_right (invTail_integral hl hT hN hN0 hd) hg).trans (by linarith)

lemma tail_dual (hp : 0 < δ) (i : Fin (n+1)) (f g : L2Simplex (n+1)) (T : ℝ) :
    2*T*⟪f-short i δ f,g⟫ ≤ T^2*coordMass f i + δ⁻¹*⟪tail i hp g,g⟫ := by
  rw [← axis_form,L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _)
      ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _)]
  refine integral_mono_ae ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _)
    (((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _).add
      ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _)) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet (n+1)),short_ae i δ f,
    Lp.coeFn_sub f (short i δ f),axis_ae i f,tail_ae i hp g] with x hx h₁ h₂ h₃ h₄
  simp only [Real.inner_apply,h₂,Pi.sub_apply,h₁,h₃,h₄,cut,invTail]
  rcases le_or_gt (x i) δ with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h)]
    linarith [mul_nonneg (hx.1 i) (sq_nonneg (T * f x))]
  · rw [ite_eq_right (not_le.mpr h),ite_eq_left h]
    have hx' := hp.trans h
    field_simp
    linarith [sq_nonneg (T*x i*f x - g x)]

lemma short_cs (i : Fin (n+1)) (f g : L2Simplex (n+1)) (T : ℝ) :
    2*T*⟪g,A_op i f⟫ ≤ T^2*J_func i g + J_func i f := by
  have h : 0 ≤ ⟪T • g-f,A_op i (T • g-f)⟫ := by
    rw [inner_A_op_self];exact integral_nonneg (fun _ => sq_nonneg _)
  have he : ⟪f,A_op i g⟫ = ⟪g,A_op i f⟫ := by
    rw [real_inner_comm]; exact A_op_isSymmetric i _ _
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,inner_smul_right,
    he,inner_A_op_self] at h
  linarith

theorem short_axis_bound (hT : 0 < T) (hN : 42 ≤ log N) (hN0 : 0 < N)
    (hd : δ = exp 42 / (N*T)) (i : Fin (n+1)) (f : L2Simplex (n+1))
    (hf : 0 ≤ᵐ[μSimplex (n+1)] (f : (Fin (n+1) → ℝ) → ℝ)) :
    2*T*J_func i f ≤ T^2*coordMass f i + (log N-41)*J_func i f +
      T*‖A_op i f‖^2 + T^2*J_func i (short i δ f) := by
  have hp : 0 < δ := hd.symm ▸ by positivity
  have h₁ := mul_le_mul_of_nonneg_left (tail_fiber hT hN hN0 hd hp i f hf) (inv_pos.mpr hp).le
  rw [inv_mul_cancel_left₀ hp.ne'] at h₁
  have h₂ := tail_dual hp i f (A_op i f) T
  rw [inner_sub_left,inner_A_op_self] at h₂
  linarith [short_cs i f (short i δ f) T]

/-- The sum of all the truncated squared marginals is at least 1/M.
For a symmetric vector this gives 1/(N M) in every coordinate. -/
theorem short_mass (f : L2Simplex (n+1)) (hf : ‖f‖ = 1)
    (hpos : 0 ≤ᵐ[μSimplex (n+1)] (f : (Fin (n+1) → ℝ) → ℝ))
    (he : A_u (fun _ => 1) f = T • f) (hM : T = M_var (fun _ : Fin (n+1) => 1))
    (hT : 256 ≤ T) (hN : 42 ≤ log ((n+1:ℕ):ℝ))
    (hd : δ = exp 42 / (((n+1:ℕ):ℝ)*T)) :
    1/T ≤ ∑ i, J_func i (short i δ f) := by
  let N := ((n+1:ℕ):ℝ)
  have ht0 : 0 < T := by linarith
  have hn : 0 < N := by unfold N; positivity
  have hm := mass_near_norm (u := fun _ : Fin (n+1) => (1:ℝ)) (fun _ => zero_lt_one)
    (fun _ => le_rfl) hT (by linarith)
  have hD := (eigen_second_moment (fun _ => zero_le_one) (fun _ => le_rfl)
    he hf (by linarith) (by linarith) hm).1
  simp only [fiberEnergy,one_mul] at hD
  have hJ := eigen_energy he hf
  rw [inner_A_u_self] at hJ
  simp only [one_mul] at hJ
  have hX : ∑ i, coordMass f i ≤ 1 := by
    have h := coord_add_slack f
    rw [hf] at h;linarith [slackMass_nonneg f]
  have hb : log N + sieveConstant ≤ T := by
    rw [hM];exact sieveConstant_spec.2.2 _ (Nat.succ_pos n)
  have h₁ : log N ≤ T+1 := by
    linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds]
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    short_axis_bound ht0 hN hn hd i f hpos)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hJ] at h₂
  have hl : T ≤ T^2 * ∑ i, J_func i (short i δ f) := by
    change log ((n+1:ℕ):ℝ) ≤ T+1 at h₁
    linarith [mul_le_mul_of_nonneg_left hX (sq_nonneg T),
      mul_le_mul_of_nonneg_left hD ht0.le,mul_le_mul_of_nonneg_right h₁ ht0.le]
  rw [div_le_iff₀ ht0]
  apply le_of_mul_le_mul_left _ ht0
  linarith

lemma short_perm (i : Fin (n+1)) (σ : Equiv.Perm (Fin (n+1))) (δ : ℝ) (f : L2Simplex (n+1)) :
    permL2 σ (short (σ.symm i) δ f) = short i δ (permL2 σ f) := by
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ (short (σ.symm i) δ f), short_ae i δ (permL2 σ f),
    permL2_ae_eq σ f,(permL2_measurePreserving σ).quasiMeasurePreserving.ae
      (short_ae (σ.symm i) δ f)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp

theorem short_fiber_mass (f : L2Simplex (n+1)) (hf : ‖f‖ = 1)
    (hpos : 0 ≤ᵐ[μSimplex (n+1)] (f : (Fin (n+1) → ℝ) → ℝ))
    (he : A_u (fun _ => 1) f = T • f) (hM : T = M_var (fun _ : Fin (n+1) => 1))
    (hT : 256 ≤ T) (hN : 42 ≤ log ((n+1:ℕ):ℝ))
    (hd : δ = exp 42 / (((n+1:ℕ):ℝ)*T)) (i : Fin (n+1)) :
    1 / (((n+1:ℕ):ℝ)*T) ≤ J_func i (short i δ f) := by
  have h := short_mass f hf hpos he hM hT hN hd
  have hne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; norm_num)
  rw [hM] at he
  have hj (j : Fin (n+1)) : J_func j (short j δ f) = J_func i (short i δ f) := by
    let σ := Equiv.swap i j
    have hp := maximizer_perm_invariant (u := fun _ => (1:ℝ)) (σ := σ)
      (fun _ => zero_lt_one) rfl hne hpos he
    have hh := J_func_permL2 i σ (short (σ.symm i) δ f)
    rw [short_perm,hp,show σ.symm i = j from Equiv.swap_apply_left _ _] at hh
    exact hh.symm
  rw [Finset.sum_congr rfl (fun j _ => hj j),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have ht : 0 < T := by linarith
  rw [div_le_iff₀ ht] at h
  rw [div_le_iff₀ (by positivity)]; linarith

end
end MaynardTaoAnalytic.ShortFiber
