module

public import MaynardTaoAnalytic.MarginalDual

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Scalar estimates for the mass, response and correlation of rows. -/
open Set Topology
variable {n : ℕ} {a : Fin n → ℝ} {B T m D : ℝ} {F : Vec (n+1) → ℝ}

def w (m D t : ℝ) := (D+m*t)⁻¹

lemma w_pos (hm : 0 < m) (hd : 0 < D) {t : ℝ} (ht : 0 ≤ t) : 0 < w m D t :=
  inv_pos.mpr (by positivity)

lemma w_le (hm : 0 < m) (hd : 0 < D) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    w m D t ≤ w m D s := by
    simp only [w,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma Model.p_den (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) {z : ℝ} :
    (D+m*z)*p F z ≤ response B F z := by
  by_cases h : 1 < z
  · have ho := hf.toFit.row_off (t:=z) (fun hh => h.not_ge hh.2)
    simp [p,response,ho,mass,dot]
  have h₁ : qForm a (row F z) ≤ (1-z)*m*mass (row F z) := by
    have hc : Continuous (fun s : ℝ => s*m*mass (row F z)) := by fun_prop
    apply ge_of_tendsto ((hc.tendsto (1-z)).mono_left (nhdsWithin_le_nhds (s:=Ioi (1-z))))
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 1-z < s at hs
    rw [hm]
    exact qForm_bound ((hf.toFit.row z).widen hs.le) (by linarith) a
  have h₂ := hf.row_identity z
  unfold p at *
  rw [hd];linarith

lemma Model.p_le (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) {z : ℝ} (hz : 0 ≤ z) :
    p F z ≤ w m D z * response B F z := by
  rw [w,le_inv_mul_iff₀ (by positivity)]
  exact hf.p_den hm hd (z:=z)

lemma Model.resp_le (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) {z : ℝ} (hz : 0 ≤ z) :
    response B F z ≤ w m D z * J B F := by
  have h₁ := hf.p_le hm hd hm0 hd0 hz
  have h₂ := dot_young (hf.toFit.row_unit z) hf.toFit.marg 1 (w m D z * B)
  apply le_of_mul_le_mul_left _ (w_pos hm0 hd0 hz)
  unfold J response p at *
  linarith

lemma Model.row_cap (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) {z : ℝ} (hz : 0 ≤ z) :
    p F z ≤ J B F * w m D z ^ 2 := by
  refine (hf.p_le hm hd hm0 hd0 hz).trans ?_
  refine (mul_le_mul_of_nonneg_left (hf.resp_le hm hd hm0 hd0 hz)
    (w_pos hm0 hd0 hz).le).trans_eq ?_
  ring

lemma Model.corr_cap (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) {z : ℝ} (hz : 0 ≤ z) (t c : ℝ) :
    2*c*corr F t z - c^2*response B F z ≤ w m D z * p F t := by
  have h₁ := mul_le_mul_of_nonneg_left (hf.p_den hm hd (z:=z)) (sq_nonneg c)
  have h₂ := dot_young (hf.toFit.row_unit t) (hf.toFit.row_unit z) 1 (c*(D+m*z))
  rw [w,le_inv_mul_iff₀ (by positivity : 0 < D+m*z)]
  unfold corr p at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ D+m*z by positivity),h₂]

end
end MaynardTaoAnalytic.Relative

