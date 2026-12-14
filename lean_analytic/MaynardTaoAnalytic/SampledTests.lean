module

public import MaynardTaoAnalytic.CoordinateProjection

public import MaynardTaoAnalytic.JointQuantiles

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A one-coordinate replacement estimate with no maximizer
hypothesis. The costs are averaged over the ordered sample. -/
open Topology Set
variable {n k : ℕ} {f : L2Simplex (n+2)} {β : ℝ}

def cost (f : L2Simplex (n+2)) (β : ℝ) (i : Fin (n+2)) :=
  ((∫ x, distSq f i x) + 2*β^2*(1+pMass f i))/(2*β)

lemma replacement_bound (hf : ‖f‖ = 1) (hβ : 0 < β)
    (i : Fin (n+2)) {H : Vec (n+2) → ℝ} (hm : Measurable H)
    (hh : ∀ x, |H x| ≤ 1) (he : zeroMeanAt H i) :
    |∫ x, (onSimplex (n+2) f x)^2 * H x| ≤ cost f β i := by
  let u := onSimplex (n+2) f
  let v := factorized f i
  have h₁ := L2Simplex.integrable_sq_onSimplex f
  have h₂ := (pMass_factor f i).1
  have hu := integrable_test h₁ hm hh
  have hv := integrable_test h₂ hm hh
  have hz : (∫ x,v x^2 * H x) = 0 := factor_zero_integrable i h₂ hm hh he
  have hI : (∫ x,u x^2) = 1 := by
    change I_func _ f = _;rw [L2Simplex.I_func_eq_norm_sq,hf,one_pow]
  have hJ : (∫ x,v x^2) = pMass f i := (pMass_factor f i).2.1
  have hd := distSq_int f i
  have ha : Integrable (fun x => u x^2 - v x^2) volume := h₁.sub h₂
  have hs : Integrable (fun x => u x^2 + v x^2) volume := h₁.add h₂
  unfold cost
  rw [le_div_iff₀ (by positivity),mul_comm,← hI,← hJ,← integral_add h₁ h₂,← integral_const_mul,
    ← integral_add hd (hs.const_mul _)]
  have heu : (∫ x,(onSimplex (n+2) f x)^2 * H x) = ∫ x,(u x^2-v x^2)*H x := by
    have hiu : Integrable (fun x => u x^2 * H x) volume := hu
    have hiv : Integrable (fun x => v x^2 * H x) volume := hv
    simp only [sub_mul]
    rw [integral_sub hiu hiv,hz,sub_zero]
  rw [heu]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity : 0 ≤ 2*β)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono ((integrable_test ha hm hh).abs.const_mul _) (hd.add (hs.const_mul _))
    fun x => ?_
  change 2*β * |(u x^2-v x^2)*H x| ≤ (u x-v x)^2 + 2*β^2*(u x^2+v x^2)
  rw [abs_mul,← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (hh x)).trans ?_
  rw [← abs_of_pos (show 0 < 2*β by positivity),← abs_mul,abs_le]
  constructor <;> linarith [sq_nonneg (u x-v x-β*(u x+v x)),
    sq_nonneg (u x-v x+β*(u x+v x)),sq_nonneg (β*(u x-v x))]

lemma average_cost (hf : ‖f‖ = 1) (hβ : 0 < β) :
    (∑ i,cost f β i) / ((n+2:ℕ):ℝ) ≤ (meanDist f + 4*β^2)/(2*β) := by
  let N := ((n+2:ℕ):ℝ)
  have hn : 0 < N := by unfold N; positivity
  unfold meanDist cost
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have h := mul_le_mul_of_nonneg_left (pMass_total hf) (sq_nonneg β)
  field_simp
  linarith

noncomputable def samples (k n : ℕ) := Fintype.card (Fin k ↪ Fin (n+2))

lemma cost_sum (g : Fin (n+2) → ℝ) (l : Fin k) :
    ((n+2:ℕ):ℝ) * (∑ j : Fin k ↪ Fin (n+2),g (j l)) = samples k n * ∑ i,g i := by
  let R (i : Fin (n+2)) := ∑ j : Fin k ↪ Fin (n+2),if j l = i then g i else 0
  have he (i a : Fin (n+2)) :
      (∑ j : Fin k ↪ Fin (n+2),if j l = i then g i else 0) =
        ∑ j : Fin k ↪ Fin (n+2),if j l = a then g i else 0 := by
    refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) (Equiv.swap i a)) _ _ fun j => ?_
    change (if j l = i then _ else _) = if Equiv.swap i a (j l) = a then _ else _
    simp only [show Equiv.swap i a (j l) = a ↔ j l = i by
      rw [← Equiv.eq_symm_apply];simp]
  have h (i : Fin (n+2)) : ((n+2:ℕ):ℝ)*R i = samples k n*g i := by
    have h₁ := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => he i a)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_comm (s := Finset.univ (α:=Fin (n+2))) (t := Finset.univ
        (α:=Fin k ↪ Fin (n+2)))] at h₁
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul] at h₁
    exact h₁
  have hsum : (∑ j : Fin k ↪ Fin (n+2),g (j l)) = ∑ i,R i := by
    unfold R;rw [Finset.sum_comm];simp
  rw [hsum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

def sampledMean (k : ℕ) (f : L2Simplex (n+2)) (H : Vec k → ℝ) :=
  (∑ j : Fin k ↪ Fin (n+2),joint f j H)/(samples k n : ℝ)

lemma sampled_bound (hf : ‖f‖ = 1) (hβ : 0 < β)
    {H : Vec k → ℝ} (hm : Measurable H) (hh : ∀ x, H x ∈ Icc (0:ℝ) 1)
    (hkn : k ≤ n+2) :
    |sampledMean k f H - ∫ x in unitCube k, H x| ≤
      k * ((meanDist f + 4*β^2)/(2*β)) := by
  let V := ∫ x in unitCube k,H x
  let J := Fin k ↪ Fin (n+2)
  let L := (samples k n:ℝ)
  let N := ((n+2:ℕ):ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hkn⟩)
  have hN : 0 < N := by unfold N;positivity
  have hj (j : J) : |joint f j H - V| ≤ ∑ i, cost f β (j i) :=
    joint_replacement hf (cost f β) (fun i W hm hh he => replacement_bound hf hβ i hm hh he)
      hm hh j.injective
  have h := (Finset.abs_sum_le_sum_abs (fun j : J => joint f j H - V) Finset.univ).trans
    (Finset.sum_le_sum fun j _ => hj j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_comm (s := Finset.univ (α:=J)) (t := Finset.univ (α:=Fin k))] at h
  have hc (i : Fin k) : (∑ j : J,cost f β (j i)) = L*((∑ a,cost f β a)/N) := by
    apply mul_left_cancel₀ hN.ne'
    exact (cost_sum (cost f β) i).trans (by field_simp;exact mul_comm _ _)
  rw [Finset.sum_congr rfl (fun i _ => hc i),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  have he : sampledMean k f H - V = ((∑ j : J,joint f j H) - L*V)/L := by
    rw [sub_div,mul_div_cancel_left₀ _ hL.ne'];rfl
  rw [he,abs_div,abs_of_pos hL,div_le_iff₀ hL]
  refine h.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (average_cost hf hβ)
    (show 0 ≤ (k:ℝ)*L by positivity)
  unfold N;linarith

/-- Uniform sampling of an ordered tuple of distinct coordinates,
followed by the quantile map, converges in total variation to independent
uniforms. The event is quantified after the dimension threshold. -/
theorem sampled_quantile_tv {F : ∀ n,L2Simplex (n+2)} (hF : Near F)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, k ≤ n+2 ∧ ∀ B : Set (Vec k), MeasurableSet B →
      |(∑ j : Fin k ↪ Fin (n+2), ∫ x in (sample j) ⁻¹' B, (onSimplex (n+2) (F n) x)^2) /
         (samples k n:ℝ) - volume.real (B ∩ unitCube k)| < ε := by
  let β := ε/(4*((k:ℝ)+1))
  have hb : 0 < β := by unfold β;positivity
  have h := (((near_product_limit hF).add_const (4*β^2)).div_const (2*β)).const_mul (k:ℝ)
  have hl : (k:ℝ)*((0+4*β^2)/(2*β)) < ε := by
    rw [zero_add,show 4*β^2/(2*β) = 2*β by field_simp;ring]
    unfold β
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  filter_upwards [h.eventually (gt_mem_nhds hl),eventually_ge_atTop k] with n hn hn'
  have hkn : k ≤ n+2 := by omega
  refine ⟨hkn,fun B hB => ?_⟩
  let H := B.indicator (fun _ => (1:ℝ))
  have hh (x) : H x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ B <;> simp [H,hx]
  have ht := (sampled_bound (hF.unit n) hb (measurable_const.indicator hB) hh hkn).trans_lt hn
  have he (j : Fin k ↪ Fin (n+2)) :
      joint (F n) j H = ∫ x in (sample j) ⁻¹' B, (onSimplex (n+2) (F n) x)^2 := by
    rw [joint,← integral_indicator (hB.preimage (sample_meas j))]
    congr 1;ext x
    by_cases hx : sample j x ∈ B <;> simp [H,hx]
  unfold sampledMean at ht
  rw [Finset.sum_congr rfl (fun j _ => he j)] at ht
  change |(_ : ℝ) - ∫ x in unitCube k,H x| < ε at ht
  unfold H at ht
  rw [setIntegral_indicator hB,setIntegral_const,smul_eq_mul,mul_one,inter_comm] at ht
  exact ht

end
end MaynardTaoAnalytic.Empirical
