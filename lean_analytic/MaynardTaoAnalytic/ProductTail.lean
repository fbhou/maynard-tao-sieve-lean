module

public import MaynardTaoAnalytic.NearQuantiles

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Squared mass of the product comparison function, on the full
space and on the part beyond the coordinate cutoff. -/
open Set Topology
variable {n : ℕ} {b k : ℝ}

lemma shape_tail (hb : 0 < b) (hk : 0 < k) :
    (∫ t in Ioi (k/b), shape b t^2) = 1/(1+k) := by
  have ht : Tendsto (quantile b) atTop (𝓝 1) := by
    have h := (tendsto_atTop_add_const_left _ (1:ℝ)
      (tendsto_id.const_mul_atTop hb)).inv_tendsto_atTop
    unfold quantile
    simpa only [sub_zero,Pi.inv_apply,id_eq] using h.const_sub 1
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a:=k/b)
    (fun x hx => shape_deriv hb x ((div_pos hk hb).le.trans hx))
    (fun _ _ => sq_nonneg _) ht,quantile,mul_div_cancel₀ _ hb.ne']
  ring

def pMass (f : L2Simplex (n+2)) (i : Fin (n+2)) :=
  (↑(n+2:ℕ):ℝ)/Mk_val (n+2) * J_func i f

lemma pMass_factor (f : L2Simplex (n+2)) (i : Fin (n+2)) :
    Integrable (fun x => factorized f i x ^ 2) volume ∧
    (∫ x, factorized f i x ^ 2) = pMass f i ∧
    ∀ k : ℝ, 0 < k → (∫ x in {v : Vec (n+2) | k/scale n < v i},factorized f i x ^ 2) =
      1/(1+k) * pMass f i := by
  let N := ((n+2:ℕ):ℝ)
  let T := Mk_val (n+2)
  have ht : 0 < T := (M_var_nonneg _).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  have hn : 0 < N := by unfold N; positivity
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  let W (t : ℝ) := shape (scale n) t ^ 2
  let Y (y : Vec (n+1)) := N/T * T_op i f y ^ 2
  have he (p : ℝ × Vec (n+1)) : factorized f i (e.symm p)^2 = W p.1 * Y p.2 := by
    change (productTrial N T i f (i.insertNth p.1 p.2))^2 = _
    simp only [productTrial,A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
      mul_pow,Real.sq_sqrt (by positivity : 0 ≤ N/T)]
    rfl
  have hs := shape_norm (scale_pos n)
  have hv : (∫ y,Y y) = pMass f i := by unfold Y;rw [integral_const_mul];rfl
  refine ⟨?_,?_,?_⟩
  · apply (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp
    rw [Measure.volume_eq_prod]
    change Integrable (fun p : ℝ × Vec (n+1) => factorized f i (e.symm p)^2) (volume.prod volume)
    simp only [he]
    exact hs.1.mul_prod ((T_op_sq_integrable i f).const_mul _)
  · rw [← hmp.integral_comp' (g := fun x => factorized f i x ^ 2),Measure.volume_eq_prod]
    simp only [he]
    rw [integral_prod_mul,hv,show (∫ t,W t) = 1 from hs.2,one_mul]
  · intro k hk
    let S := {v : Vec (n+2) | k/scale n < v i}
    have hm : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply _)
    rw [← integral_indicator hm,← hmp.integral_comp' (g:=S.indicator (fun x => factorized f i x^2)),
      Measure.volume_eq_prod]
    have hh (p : ℝ × Vec (n+1)) : S.indicator (fun x => factorized f i x^2) (e.symm p) =
        (Ioi (k/scale n)).indicator W p.1 * Y p.2 := by
      have hi : e.symm p ∈ S ↔ p.1 ∈ Ioi (k/scale n) := by
        change k/scale n < i.insertNth (α:=fun _ => ℝ) p.1 p.2 i ↔ _
        rw [Fin.insertNth_apply_same];rfl
      by_cases hp : p.1 ∈ Ioi (k/scale n)
      · rw [indicator_of_mem (hi.mpr hp),indicator_of_mem hp,he]
      · rw [indicator_of_notMem (mt hi.mp hp),indicator_of_notMem hp,zero_mul]
    simp_rw [hh]
    rw [integral_prod_mul,hv,integral_indicator measurableSet_Ioi,
      show (∫ t in Ioi (k/scale n), W t) = _ from shape_tail (scale_pos n) hk]

lemma pMass_total {f : L2Simplex (n+2)} (hf : ‖f‖ = 1) :
    ∑ i,pMass f i ≤ ((n+2:ℕ):ℝ) := by
  have ht : 0 < Mk_val (n+2) := (M_var_nonneg _).trans_lt
    (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  have h := inner_A_u_le_M_var (fun _ => 1) f
  rw [inner_A_u_self,hf,one_pow,mul_one] at h
  simp only [one_mul] at h
  unfold pMass
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n+2:ℕ):ℝ)/Mk_val (n+2))).trans
    (div_mul_cancel₀ _ ht.ne').le

def distSq (f : L2Simplex (n+2)) (i : Fin (n+2)) (x : Vec (n+2)) :=
  (onSimplex (n+2) f x - factorized f i x)^2

lemma distSq_int (f : L2Simplex (n+2)) (i : Fin (n+2)) : Integrable (distSq f i) volume := by
  have ht : 0 < Mk_val (n+2) := (M_var_nonneg _).trans_lt
    (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
  have h₁ := L2Simplex.integrable_sq_onSimplex f
  have h₂ := (pMass_factor f i).1
  have h₃ : Integrable (fun x => onSimplex (n+2) f x * factorized f i x) volume :=
    prod_mix (by positivity) ht i f
  convert (h₁.add h₂).sub (h₃.const_mul 2) using 1
  ext x;simp only [distSq,Pi.add_apply,Pi.sub_apply];ring

lemma low_residue (f : L2Simplex (n+2)) (i : Fin (n+2)) (d : ℝ) :
    (∫ x in {v : Vec (n+2) | v i ≤ d}, distSq f i x) =
      residue i ((n+2:ℕ):ℝ) (Mk_val (n+2)) d (onSimplex (n+2) f) := by
  let S := {v : Vec (n+2) | v i ≤ d}
  have hm : MeasurableSet S := measurableSet_le (measurable_pi_apply _) measurable_const
  have hi := (distSq_int f i).indicator hm
  rw [← integral_indicator hm,slice_integral i hi,integral_integral_swap (slice_integrable i hi)]
  unfold residue
  congr 1;ext y
  rw [← integral_indicator measurableSet_Icc]
  congr 1;ext t
  have he : i.insertNth t y ∈ S ↔ t ≤ d := by
    change i.insertNth (α:=fun _ => ℝ) t y i ≤ d ↔ _
    rw [Fin.insertNth_apply_same]
  by_cases ht : t ≤ d
  · rw [indicator_of_mem (he.mpr ht)]
    by_cases h : 0 ≤ t
    · rw [indicator_of_mem (show t ∈ Icc (0:ℝ) d from ⟨h,ht⟩)]
      have hT : 0 < Mk_val (n+2) := (M_var_nonneg _).trans_lt
        (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
      let N := ((n+2:ℕ):ℝ)
      let T := Mk_val (n+2)
      have hn : 0 < N := by unfold N;positivity
      have hh : T_op i (onSimplex (n+2) f) y = T_op i f y := by
        unfold T_op;rw [(trial_ext f).extended]
      rw [distSq,hh]
      have hv : factorized f i (i.insertNth t y) = T_op i f y / weight N T t := by
        change productTrial N T i f _ = _
        rw [productTrial,Fin.insertNth_apply_same,shape,indicator_of_mem
          (show t ∈ Ici (0:ℝ) from h)]
        have hs : √(N*T)*√(N/T) = N := by
          rw [← Real.sqrt_mul (by positivity),show N*T*(N/T) = N^2 by
            have hT' : 0 < T := hT;field_simp,Real.sqrt_sq hn.le]
        rw [div_mul_eq_mul_div,← mul_assoc,hs]
        simp only [A_raw,Fin.insertNth_apply_succAbove,weight]
        have hT' : 0 < T := hT
        field_simp
      rw [hv]
    · have hx : i.insertNth t y ∉ simplex (n+2) := fun h' =>
        h ((mem_simplex_insertNth i t y).mp h').2.1
      simp [h,distSq,factorized,productTrial,shape,onSimplex,hx]
  · rw [indicator_of_notMem (mt he.mp ht),indicator_of_notMem (show t ∉ Icc (0:ℝ) d from fun h => ht h.2)]

def longMass (f : L2Simplex (n+2)) (d : ℝ) (i : Fin (n+2)) :=
  ∫ x in {x : Vec (n+2) | d < x i}, (onSimplex (n+2) f x)^2

lemma dist_bound (f : L2Simplex (n+2)) (i : Fin (n+2)) (hk : 0 < k) :
    let d := k/scale n
    (∫ x, distSq f i x) ≤ residue i ((n+2:ℕ):ℝ) (Mk_val (n+2)) d (onSimplex (n+2) f) +
      2*(longMass f d i + 1/(1+k)*pMass f i) := by
  intro d
  let S := {x : Vec (n+2) | d < x i}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply _)
  have hc : Sᶜ = {x : Vec (n+2) | x i ≤ d} := by ext;simp [S]
  rw [← integral_add_compl hm (distSq_int f i),add_comm,hc,low_residue]
  apply add_le_add_right
  rw [longMass,← (pMass_factor f i).2.2 k hk]
  have h₁ := (L2Simplex.integrable_sq_onSimplex f).integrableOn (s:=S)
  have h₂ := (pMass_factor f i).1.integrableOn (s:=S)
  rw [← integral_add h₁ h₂,← integral_const_mul]
  refine integral_mono (distSq_int f i).integrableOn ((h₁.add h₂).const_mul _) fun x => ?_
  simp only [distSq]
  linarith [sq_nonneg (onSimplex (n+2) f x + factorized f i x)]

end
end MaynardTaoAnalytic.Empirical
