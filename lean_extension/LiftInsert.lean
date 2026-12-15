module

public import LiftSat

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Normalization and the cost of the last marginal. -/
variable {n : ℕ} {B : ℝ}

def mult (n : ℕ) := √(dim n*(↑(n+4:ℕ):ℝ))/√(freq n)
def raised (B : ℝ) (u : Wave n) := (√(freq n))⁻¹ • ∑ i,place B u i

lemma mult_sq (n : ℕ) : mid n*mult n^2 = (↑(n+4:ℕ):ℝ) := by
  have h := dim_pos n
  have ht := mid_pos n
  rw [mult,div_pow,sq_sqrt (by positivity),sq_sqrt (freq_pos n).le,freq]
  field_simp

lemma raised_fit (s : Large B n) (u : Wave n) : Fit 1 (raised B u) :=
  (vector_sum Finset.univ (place_fit s u)).1.scale _

lemma raised_vec (s : Large B n) (u : Wave n) :
    vector (raised B u) = mult n • larger B u := by
  have h := dim_pos n
  obtain ⟨hf,hh⟩ := vector_sum Finset.univ (place_fit s u)
  rw [raised,vector_scale hf,hh,larger,smul_smul,mult,normer,div_mul_eq_mul_div,
    mul_inv_cancel₀ (by positivity),one_div]
  rfl

lemma raised_sym (s : Large B n) (u : Wave n) (σ : Equiv.Perm (Fin (n+4))) :
    permL2 σ (vector (raised B u)) = vector (raised B u) := by
  rw [raised_vec s,larger,permL2_smul,permL2_smul,permL2_sum]
  simp_rw [axis_perm s]
  rw [Equiv.sum_comp σ (atPos B u)]

lemma marginal_cap (s : Large B n) (u : Wave n) :
    mid n*mass (marginal (raised B u)) ≤ Mk_val (n+4)*massL B u := by
  have hf := raised_fit s u
  let v := vector (raised B u)
  have h := Low.sum_line_pair (raised_sym s u) (raised_sym s u)
  rw [real_inner_comm,real_inner_comm _ (A_op _ _)] at h
  have hi := hf.trial.energy_eq (Fin.last _)
  rw [hf.energy_last,←vector_eq hf] at hi
  rw [←hi] at h
  have hu : ⟪v,A_u (units _) v⟫ ≤ Mk_val (n+4)*⟪v,v⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact inner_A_u_le_M_var _ _
  unfold v at hu
  rw [h,raised_vec s,real_inner_smul_left,real_inner_smul_right] at hu
  apply (mul_le_mul_iff_right₀ (show 0 < mult n^2 by
    have := dim_pos n
    have := freq_pos n
    unfold mult;positivity)).mp
  rw [←mult_sq n] at hu
  unfold massL
  linarith only [hu]

lemma raised_column (s : Large B n) (u : Wave n) :
    dot (marginal (raised B u)) u.raw =
      (√(freq n))⁻¹*⟪toL2 (Charge.column u.f),atPos B u (last n)⟫ +
      dim n/√(freq n)*⟪toL2 (Charge.column u.f),atPos B u (penult n)⟫ := by
  have hf := raised_fit s u
  have he := eigenspace_above_Mk_prev_symmetric u.above.strict u.above.eigen
  let w := toL2 (Charge.column u.f)
  have hh (i : Fin (n+3)) : ⟪w,atPos B u i.castSucc⟫ = ⟪w,atPos B u (penult n)⟫ := by
    let σ := Equiv.swap i.castSucc (penult n)
    have hw : permL2 σ w = w := Charge.column_swap _ he i (Fin.last _)
    rw [←permL2_inner σ w (atPos B u i.castSucc),hw,axis_perm s,
      show σ i.castSucc=penult n from Equiv.swap_apply_left _ _]
  unfold w at hh
  change dot _ (extSimplex u.f) = _
  rw [←Bridge.column_form _ hf,←vector_eq hf,raised,vector_scale
    (vector_sum Finset.univ (place_fit s u)).1,(vector_sum Finset.univ (place_fit s u)).2]
  change ⟪_,(√(freq n))⁻¹ • ∑ i,atPos B u i⟫ = _
  rw [real_inner_smul_right,inner_sum,Fin.sum_univ_castSucc]
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,last,dim]
  ring

end
end XorOpenProblems.Transition
