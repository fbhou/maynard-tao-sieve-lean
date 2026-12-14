module

public import MaynardTaoAnalytic.UpperRegularity
public import MaynardTaoAnalytic.OddSpectrum

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A real spectral consequence of the second variational bound. Remove
the top eigendirection before applying the norm bound on the spectrum. -/
open Set Gap
variable {n : ℕ} {u : Fin (n+2) → ℝ}

def topLine (hu : ∀ i,0 < u i) : L2Simplex (n+2) →L[ℝ] L2Simplex (n+2) :=
  1 - (H_perp hu).subtypeL.comp (Q_perp hu)

lemma topLine_apply (hu : ∀ i,0 < u i) (x : L2Simplex (n+2)) :
    topLine hu x = ⟪x,Fhat hu⟫ • Fhat hu := by
  change x-(Q_perp hu x).1 = _
  rw [Q_perp_coe,sub_sub_cancel]

lemma topLine_idem (hu : ∀ i,0 < u i) (x : L2Simplex (n+2)) :
    topLine hu (topLine hu x) = topLine hu x := by
  simp only [topLine_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,(Fhat_spec hu).1,one_pow,mul_one]

lemma topLine_unit (hu : ∀ i,0 < u i) {t : ℝ} (ht : 0 < t) (hne : t ≠ M_var u) :
    IsUnit (1-(M_var u/t) • topLine hu) := by
  let P := topLine hu
  let c := M_var u/t
  let d := M_var u/(t-M_var u)
  have hz : d-c-c*d = 0 := by
    have hm := sub_ne_zero.mpr hne
    unfold d c;field_simp;ring
  have h₁ : (1-c • P)*(1+d • P) = 1 := by
    apply ContinuousLinearMap.ext;intro x
    change x+d • topLine hu x - c • topLine hu (x+d • topLine hu x) = x
    rw [map_add,map_smul,topLine_idem,smul_add,smul_smul]
    have he := congrArg (fun r : ℝ => r • topLine hu x) hz
    simp only [sub_smul,zero_smul] at he
    rw [show d • topLine hu x = c • topLine hu x + (c*d) • topLine hu x by
      rw [sub_eq_zero] at he;exact (sub_eq_iff_eq_add'.mp he)]
    abel
  have h₂ : (1+d • P)*(1-c • P) = 1 := by
    have hc : Commute (c • P) (d • P) := by
      change (c • P)*(d • P) = (d • P)*(c • P)
      apply ContinuousLinearMap.ext;intro x
      change c • P (d • P x) = d • P (c • P x)
      rw [map_smul,map_smul,smul_comm]
    exact ((Commute.one_left _).add_left ((Commute.one_right _).sub_right hc.symm)).eq.trans h₁
  exact ⟨⟨_,_,h₁,h₂⟩,rfl⟩

def restOp (hu : ∀ i,0 < u i) :=
  (H_perp hu).subtypeL.comp ((A_u_perp hu).comp (Q_perp hu))

lemma restOp_norm (hu : ∀ i,0 < u i) : ‖restOp hu‖ ≤ lambda2 hu := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A_u_perp hu)) (fun x => ?_)
  change ‖(A_u_perp hu) (Q_perp hu x)‖ ≤ _
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h := (ContinuousLinearMap.le_opNorm (Q_perp hu) x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Q_perp_norm_le_one hu))
  exact mul_le_mul_of_nonneg_left h (norm_nonneg (A_u_perp hu))

lemma split_resolvent (hu : ∀ i,0 < u i) {t : ℝ} (ht : 0 < t) :
    algebraMap ℝ _ t - A_u u = (algebraMap ℝ _ t - restOp hu)*(1-(M_var u/t) • topLine hu) := by
  have he (x) : restOp hu x = A_u u x - M_var u • topLine hu x := by
    change A_u u (Q_perp hu x).1 = _
    rw [Q_perp_coe,topLine_apply,map_sub,map_smul,(Fhat_spec hu).2.2,smul_comm]
  have h₀ (x) : restOp hu (topLine hu x) = 0 := by
    rw [he,topLine_idem,topLine_apply,map_smul,(Fhat_spec hu).2.2,smul_comm,sub_self]
  apply ContinuousLinearMap.ext;intro x
  simp only [sub_apply,mul_apply_eq_comp,one_apply_eq_self,smul_apply,ContinuousLinearMap.algebraMap_apply,
    map_sub,map_smul,h₀,sub_zero,smul_smul,div_mul_cancel₀ _ ht.ne',he x]
  abel

lemma spectrum_upper (hu : ∀ i,0 < u i) {t : ℝ} (ht : lambda2 hu < t) :
    t ∈ spectrum ℝ (A_u u) ↔ t = M_var u := by
  have hp := lt_of_le_of_lt (show 0 ≤ lambda2 hu from norm_nonneg (A_u_perp hu)) ht
  constructor
  · intro hm
    by_contra hne
    have : Nontrivial (L2Simplex (n+2)) := ⟨⟨oneL2 _,0,oneL2_ne_zero _⟩⟩
    have hs : t ∉ spectrum ℝ (restOp hu) := by
      intro h
      have h' := (spectrum.norm_le_norm_of_mem h).trans (restOp_norm hu)
      rw [Real.norm_of_nonneg hp.le] at h'
      exact ht.not_ge h'
    rw [spectrum.mem_iff,split_resolvent hu hp] at hm
    rw [spectrum.mem_iff,not_not] at hs
    exact hm (hs.mul (topLine_unit hu hp hne))
  intro htm;subst t
  rw [spectrum.mem_iff]
  rintro ⟨w,hw⟩
  have h := DFunLike.congr_fun w.inv_val (Fhat hu)
  rw [hw,mul_apply_eq_comp,sub_apply,ContinuousLinearMap.algebraMap_apply,(Fhat_spec hu).2.2,
    sub_self,map_zero,one_apply_eq_self] at h
  have h₁ := congrArg norm h
  rw [norm_zero,(Fhat_spec hu).1] at h₁
  exact zero_ne_one h₁

theorem exact_of_second (h : second n ≤ Mk_val (n+1)) :
    spectrum ℝ (A_u (units (n+2))) ∩ Ioi (Mk_val (n+1)) = {Mk_val (n+2)} ∧
    gap n = Mk_val (n+2)-Mk_val (n+1) := by
  have he : second n = Mk_val (n+1) := le_antisymm h
    ((boundary n).symm.le.trans (B_const_le_lambda2 (units_pos _)))
  refine ⟨?_,by rw [gap_eq,he]⟩
  ext t
  rw [mem_inter_iff,mem_Ioi,mem_singleton_iff]
  constructor
  · exact fun ht => (spectrum_upper (units_pos _) (h.trans_lt ht.2)).mp ht.1
  rintro rfl
  have hl := Mk_val_strict_mono (Nat.lt_succ_self (n+1))
  exact ⟨(spectrum_upper (units_pos _) (h.trans_lt hl)).mpr rfl,hl⟩

end
end MaynardTaoAnalytic.Low

