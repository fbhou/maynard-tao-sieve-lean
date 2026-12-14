module

public import MaynardTaoAnalytic.CubeTests

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Joint marginal tests on arbitrary distinct coordinates. -/
open Set Topology
variable {k n : ℕ}

def sample (j : Fin k → Fin (n+2)) (x : Vec (n+2)) : Vec k :=
  fun i => quantile (scale n) (x (j i))

lemma sample_meas (j : Fin k → Fin (n+2)) : Measurable (sample j) := by
  have h : Measurable (quantile (scale n)) := by unfold quantile;fun_prop
  exact Measurable.of_eval fun i => h.comp (measurable_pi_apply _)

lemma avg_zero {H : Vec (k+1) → ℝ} (hm : Measurable H) (hh : ∀ x, H x ∈ Icc (0:ℝ) 1)
    {j : Fin (k+1) → Fin (n+2)} (hj : Function.Injective j) :
    zeroMeanAt (fun x => H (sample j x) - headAvg H (sample (j ∘ Fin.succ) x)) (j 0) := by
  intro y
  let i := j 0
  let z (t : ℝ) := i.insertNth (α:=fun _ => ℝ) t y
  let v := sample (j ∘ Fin.succ) (z 0)
  let a (s : ℝ) := (0:Fin (k+1)).insertNth (α:=fun _ => ℝ) s v
  have htail (t : ℝ) : sample (j ∘ Fin.succ) (z t) = v := by
    ext l
    have hn : j l.succ ≠ i := fun he => Fin.succ_ne_zero l (hj he)
    obtain ⟨p,hp⟩ : ∃ p,i.succAbove p = j l.succ := by
      have aux (b : Fin (n+2)) (h : b ≠ i) : ∃ p,i.succAbove p = b := by
        revert h
        refine i.succAboveCases ?_ ?_ b
        · exact fun he => (he rfl).elim
        · exact fun p _ => ⟨p,rfl⟩
      exact aux _ hn
    simp only [v,z,sample,Function.comp_apply,← hp,Fin.insertNth_apply_succAbove]
  have hsample (t : ℝ) : sample j (z t) = a (quantile (scale n) t) := by
    ext l
    refine (0:Fin (k+1)).succAboveCases ?_ ?_ l
    · simp only [a,sample,z,i,Fin.insertNth_apply_same]
    · intro p
      unfold a
      rw [Fin.insertNth_apply_succAbove]
      exact congrFun (htail t) p
  let G (s) := H (a s) - headAvg H v
  have hg : Measurable (fun s => H (a s)) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    exact hm.comp (e.symm.measurable.comp (measurable_id.prodMk (show Measurable (fun _ : ℝ => v) from measurable_const)))
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) 1) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h := integrable_test hi hg (fun s => (abs_of_nonneg (hh _).1).le.trans (hh _).2)
  simp only [one_mul] at h
  change (∫ t, shape (scale n) t ^ 2 *
    (H (sample j (z t)) - headAvg H (sample (j ∘ Fin.succ) (z t)))) = 0
  simp_rw [hsample,htail]
  rw [quantile_change (scale_pos n) G]
  unfold G
  rw [integral_sub h (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal
      zero_le_one,one_mul]
  exact sub_self _

def joint (f : L2Simplex (n+2)) (j : Fin k → Fin (n+2)) (H : Vec k → ℝ) :=
  ∫ x, (onSimplex (n+2) f x)^2 * H (sample j x)

lemma joint_replacement {f : L2Simplex (n+2)} (hf : ‖f‖ = 1) (e : Fin (n+2) → ℝ)
    (htest : ∀ i, ∀ W : Vec (n+2) → ℝ, Measurable W → (∀ x, |W x| ≤ 1) →
      zeroMeanAt W i → |∫ x, (onSimplex (n+2) f x)^2 * W x| ≤ e i)
    {H : Vec k → ℝ} (hm : Measurable H) (hh : ∀ x, H x ∈ Icc (0:ℝ) 1)
    {j : Fin k → Fin (n+2)} (hj : Function.Injective j) :
    |joint f j H - ∫ x in unitCube k, H x| ≤ ∑ l, e (j l) := by
  induction k with
  | zero =>
    have he : H = fun _ => H 0 := funext fun x => congrArg H (Subsingleton.elim _ _)
    have hI : (∫ x, (onSimplex (n+2) f x)^2) = 1 := by
      change I_func _ f = 1;rw [L2Simplex.I_func_eq_norm_sq,hf,one_pow]
    rw [he,joint,integral_mul_const,hI,one_mul,setIntegral_const,smul_eq_mul,
      Measure.real,volume_unitCube,ENNReal.toReal_one,one_mul,sub_self,abs_zero]
    simp
  | succ k ih =>
    let J := j ∘ Fin.succ
    let G := headAvg H
    have hJ : Function.Injective J := hj.comp (Fin.succ_injective _)
    have hG : Measurable G := headAvg_meas hm
    have hG' := head_range hm hh
    have hme := (hm.comp (sample_meas j)).sub (hG.comp (sample_meas J))
    let W x := H (sample j x) - G (sample J x)
    have hW (x) : |W x| ≤ 1 := by
      have ha := hh (sample j x)
      have hb : G (sample J x) ∈ Icc (0:ℝ) 1 := hG' _
      unfold W;rw [abs_le]
      constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
    have ht : |joint f j H - joint f J G| ≤ e (j 0) := by
      have h := htest (j 0) W hme hW (avg_zero hm hh hj)
      have hi := L2Simplex.integrable_sq_onSimplex f
      have hi₁ := integrable_test hi (hm.comp (sample_meas j)) (fun x =>
        (abs_of_nonneg (hh _).1).le.trans (hh _).2)
      have hi₂ := integrable_test hi (hG.comp (sample_meas J)) (fun x =>
        (abs_of_nonneg (hG' _).1).le.trans (hG' _).2)
      simp only [W,mul_sub] at h
      simp only [Function.comp_apply] at hi₁ hi₂
      rw [integral_sub hi₁ hi₂] at h
      exact h
    rw [cube_reduce hm hh,Fin.sum_univ_succ]
    exact (abs_sub_le _ (joint f J G) _).trans (add_le_add ht (ih hG hG' hJ))

lemma joint_bound {f : L2Simplex (n+2)} (hf : Maximizing f) {β : ℝ} (hβ : 0 < β)
    {H : Vec k → ℝ} (hm : Measurable H) (hh : ∀ x, H x ∈ Icc (0:ℝ) 1)
    {j : Fin k → Fin (n+2)} (hj : Function.Injective j) :
    |joint f j H - ∫ x in unitCube k, H x| ≤ k*((productLoss n + 4*β^2)/(2*β)) := by
  have h := joint_replacement hf.1 (fun _ => (productLoss n + 4*β^2)/(2*β))
    (fun i _ hm hh he => coordinate_test hf i hm hh he hβ) hm hh hj
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

/-- Total-variation convergence, uniform over all ordered choices of
distinct coordinates and Borel events. -/
theorem joint_quantile_tv (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : L2Simplex (n+2)), Maximizing f →
    ∀ j : Fin k → Fin (n+2), Function.Injective j → ∀ B : Set (Vec k), MeasurableSet B →
      |(∫ x in (sample j) ⁻¹' B, (onSimplex (n+2) f x)^2) -
        volume.real (B ∩ unitCube k)| < ε := by
  let β := ε/(4*((k:ℝ)+1))
  have hb : 0 < β := by unfold β;positivity
  have h := (((productLoss_limit.add_const (4*β^2)).div_const (2*β))).const_mul (k:ℝ)
  have hl : (k:ℝ)*((0+4*β^2)/(2*β)) < ε := by
    rw [zero_add,show 4*β^2/(2*β) = 2*β by field_simp;ring]
    unfold β
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  filter_upwards [h.eventually (gt_mem_nhds hl)] with n hn
  intro f hf j hj B hB
  let H := B.indicator (fun _ => (1:ℝ))
  have hh (x) : H x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ B <;> simp [H,hx]
  have ht := (joint_bound hf hb (measurable_const.indicator hB) hh hj).trans_lt hn
  have he : joint f j H = ∫ x in (sample j) ⁻¹' B, (onSimplex (n+2) f x)^2 := by
    rw [joint,← integral_indicator (hB.preimage (sample_meas j))]
    congr 1; ext x
    by_cases hx : sample j x ∈ B <;> simp [H,hx]
  rw [he] at ht
  change |(_ : ℝ) - ∫ x in unitCube k,H x| < ε at ht
  unfold H at ht
  rw [setIntegral_indicator hB,setIntegral_const,smul_eq_mul,mul_one,inter_comm] at ht
  exact ht

end
end MaynardTaoAnalytic.Fock
