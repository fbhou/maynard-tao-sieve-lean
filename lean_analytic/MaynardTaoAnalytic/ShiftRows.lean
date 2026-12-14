module

public import MaynardTaoAnalytic.BoundaryControl
public import MaynardTaoAnalytic.RowEnvelope

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Translation and cutoff in the marked variable. -/
open Set
variable {a b s : ℝ} {n : ℕ} {F : Vec (n+1) → ℝ}

lemma trans_int (u : ℝ → ℝ) (h : a ≤ b) (s : ℝ) :
    (∫ t in Icc a b, u (t+s)) = ∫ z in Icc (a+s) (b+s),u z := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_right u,intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

lemma BFn.shift {u : ℝ → ℝ} (hu : BFn u) (s : ℝ) : BFn (fun t => u (t+s)) :=
  hu.comp (u:=fun t => t+s) (by fun_prop)

lemma BFn.translate {u : ℝ → ℝ} (hu : BFn u) (hoff : ∀ z,1 < z → u z = 0)
    (ha : a ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    (∫ t in Icc a 1,u (t+s)) = (∫ z in Icc (0:ℝ) 1,u z) - ∫ z in Icc (0:ℝ) (a+s),u z := by
  have hz : (∫ z in Icc 1 (1+s),u z) = 0 := by
    rw [integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ h => hoff _ h.1
  have h := hu.join zero_le_one (show (1:ℝ) ≤ 1+s by linarith)
  rw [hz,add_zero,hu.join (add_nonneg ha.1 hs) (by linarith [ha.2] : a+s ≤ 1+s)] at h
  rw [trans_int u ha.2];linarith

lemma Fit.p_off (hf : Fit 1 F) {z : ℝ} (hz : 1 < z) : p F z = 0 := by
  rw [p,hf.row_off (t:=z) (fun h => hz.not_ge h.2)];simp [mass]

lemma Fit.resp_off (hf : Fit 1 F) (B : ℝ) {z : ℝ} (hz : 1 < z) :
    response B F z = 0 := by
  rw [response,hf.row_off (t:=z) (fun h => hz.not_ge h.2)];simp [dot]

lemma Fit.corr_off (hf : Fit 1 F) (t : ℝ) {z : ℝ} (hz : 1 < z) :
    corr F t z = 0 := by
  rw [corr,hf.row_off (t:=z) (fun h => hz.not_ge h.2)];simp [dot]

lemma Fit.corr_shift (hf : Fit 1 F) (y : ℝ) : BFn (fun t => corr F t (t+y)) :=
  hf.corr_bdd.comp (u:=fun t => (t,t+y)) (by fun_prop)

lemma Fit.corr_right (hf : Fit 1 F) (t : ℝ) : BFn (corr F t) :=
  hf.corr_bdd.comp (u:=fun z => (t,z)) (by fun_prop)

lemma Fit.resp_shift (hf : Fit 1 F) (B : ℝ) (hs : 0 ≤ s) :
    (∫ t in Icc (0:ℝ) 1,response B F (t+s)) =
      B*mass (marginal F) - ∫ z in Icc (0:ℝ) s,response B F z := by
  rw [(hf.resp_bdd B).translate (fun _ => hf.resp_off B) ⟨le_rfl,zero_le_one⟩ hs,zero_add]
  congr 1
  unfold response
  rw [integral_const_mul,← hf.dot_marg hf.marg,dot_self]

lemma Model.p_shift {u : Fin (n+1) → ℝ} {T : ℝ} (hf : Model u T F) (hs : 0 ≤ s) :
    (∫ t in Icc (0:ℝ) 1,p F (t+s)) = 1 - ∫ z in Icc (0:ℝ) s,p F z := by
  rw [hf.toFit.p_bdd.translate (fun _ => hf.toFit.p_off) ⟨le_rfl,zero_le_one⟩ hs,zero_add,hf.p_int]

lemma Model.p_shift_le {u : Fin (n+1) → ℝ} {T : ℝ} (hf : Model u T F) (hs : 0 ≤ s) :
    (∫ t in Icc (0:ℝ) 1,p F (t+s)) ≤ 1 := by
  rw [hf.p_shift hs]
  exact sub_le_self _ (integral_nonneg fun _ => mass_pos _)

end
end MaynardTaoAnalytic.Relative

