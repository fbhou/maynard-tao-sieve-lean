module

public import BridgeRow
public import BridgeDilation

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Estimate the contribution of each short row. The polynomial used for
the loss integrates at cost at most 72/m, independently of dimension. -/

variable {n : ℕ} {g m t : ℝ}

lemma kernel_nonneg (n : ℕ) (hg : 0 < g) (hm : 0 < m) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ kernel n g m t := by
  have h := sub_pos.mpr ht.2
  have h' := mul_pos hm ht.1
  unfold kernel
  positivity

lemma kernel_small (n : ℕ) (hg : 0 < g) (hm : 0 < m) (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel n g m t * (g+(m-g)*t) ≤ 1 := by
  have hk := kernel_nonneg n hg hm ht
  have hd : 0 < g+m*t := add_pos hg (mul_pos hm ht.1)
  calc
    _ ≤ kernel n g m t * (g+m*t) := mul_le_mul_of_nonneg_left (by nlinarith [ht.1]) hk
    _ = (1-t)^n := div_mul_cancel₀ _ hd.ne'
    _ ≤ 1 := pow_le_one₀ (sub_pos.mpr ht.2).le (sub_le_self _ ht.1.le)

lemma kernel_error (n : ℕ) (hg : 0 < g) (hm : 0 < m) (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel n g m t * (1-(1-t)^n) ≤ n/m * (1-t)^n := by
  have h := sub_pos.mpr ht.2
  have h1 := ht.1
  have hd := add_pos hg (mul_pos hm h1)
  have hb : 1-(1-t)^n ≤ n*t := by
    have he := one_add_mul_le_pow (by linarith : -2 ≤ -t) n
    rw [← sub_eq_add_neg] at he
    linarith
  have hp : 0 ≤ (1-t)^n := by positivity
  rw [kernel,div_mul_eq_mul_div,mul_comm ((n:ℝ)/m),←mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp) hd.le).trans ?_
  rw [div_le_div_iff₀ hd hm]
  linarith only [show 0 ≤ (1-t)^n*n*g by positivity]

lemma score_one {f : CSimplex (n+2)}
    (hf : ‖toL2 f‖ = 1) (hm : 0 < m) (hM : m = Mk_val (n+2))
    (hg : 0 < g) (hl : 0 < m-g)
    (he : A_u (units (n+2)) (toL2 f) = (m-g) • toL2 f)
    (k : ℕ) (ha : (m/(m-g))^k ≤ 2) (hb : missed n k (m-g) ≤ 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-8*(missed n k (m-g))^2)*kernel (n+2) g m t -
         72*((↑(n+2:ℕ):ℝ)/m*(1-t)^(n+2)) ≤
    2*Relative.dot (trialRow g m f t) (extSimplex f) -
      (m*mass (trialRow g m f t)-qForm (units (n+2)) (trialRow g m f t)) := by
  have ha' : (Mk_val (n+2)/(m-g))^k ≤ 2 := by rw [←hM];exact ha
  have hd := dilation_overlap hf hl he k ha' hb (sub_pos.mpr ht.2) (sub_le_self 1 ht.1.le)
  rw [row_dot g m f ht,row_score _ hf he ht]
  have hk := kernel_nonneg (n+2) hg hm ht
  have hx := mul_le_mul_of_nonneg_left hd hk
  have hc := mul_le_mul_of_nonneg_left (kernel_small (n+2) hg hm ht)
      (mul_nonneg hk (pow_nonneg (sub_pos.mpr ht.2).le (n+2)))
  linarith only [hx,hc,kernel_error (n+2) hg hm ht]

lemma integrated_error (n : ℕ) (hm : 0 < m) :
    (∫ t in Ioo (0:ℝ) 1,72*((n:ℝ)/m*(1-t)^n)) ≤ 72/m := by
  rw [integral_const_mul,integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) (a:=0) (b:=1) 1
  simp only [sub_zero,sub_self] at h
  rw [h,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero n),sub_zero]
  field_simp
  linarith

lemma integrated_score {f : CSimplex (n+2)}
    (hf : ‖toL2 f‖ = 1) (hm : 0 < m) (hM : m = Mk_val (n+2))
    (hg : 0 < g) (hl : 0 < m-g)
    (he : A_u (units (n+2)) (toL2 f) = (m-g) • toL2 f)
    (k : ℕ) (ha : (m/(m-g))^k ≤ 2) (hb : missed n k (m-g) ≤ 1)
    (hδ : 0 ≤ 1-8*(missed n k (m-g))^2) :
    let F := stack (trialRow g m f)
    (1-8*(missed n k (m-g))^2)*((Real.log (1+m/g)-harmonicSum (n+2))/m) - 72/m ≤
      2*Relative.dot (marginal F) (extSimplex f) -
      (m*mass F-qForm (Fin.snoc (units (n+2)) 0) F) := by
  intro F
  have hF : Fit 1 F := profile_fit hg hm f
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (dilation_integral_ge hg hm) hδ)
      (integrated_error (n+2) hm)) ?_
  have hi := (kernel_cont (n+2) hg hm).integrableOn_Icc (μ:=volume) |>.mono_set Ioo_subset_Icc_self
  have hj : IntegrableOn (fun t : ℝ => 72*((↑(n+2:ℕ):ℝ)/m*(1-t)^(n+2))) (Ioo 0 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => 72*((↑(n+2:ℕ):ℝ)/m*(1-t)^(n+2))) (Icc 0 1)
    ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp := (hF.q_int (units (n+2))).integrableOn (s:=Ioo (0:ℝ) 1)
  have hq := (hF.mass_int.integrableOn (s:=Ioo (0:ℝ) 1)).integrable.const_mul m
  have hr := (((hF.dot_int (ext_fit f)).intervalInt 0 1).mono_set
    Ioo_subset_Icc_self).integrable.const_mul 2
  unfold kernel at hi
  rw [hF.q_rows,hF.mass_rows,hF.dot_marg (ext_fit f),zero_mul,add_zero,
    integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo,
    ←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_sub hq hp,
    ←integral_sub hr (hq.sub' hp),←integral_sub (hi.integrable.const_mul _) hj]
  refine setIntegral_mono_on ((hi.integrable.const_mul _).sub' hj)
    (hr.sub' (hq.sub' hp)) measurableSet_Ioo ?_
  intro t ht
  unfold F
  rw [row_stack]
  exact score_one hf hm hM hg hl he k ha hb ht

end
end XorOpenProblems.Bridge
