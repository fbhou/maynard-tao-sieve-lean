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

/-! Pairing the new marginal with the original eigenvector. For
an old insertion the output column is integrated first. -/
variable {n : ℕ} {B t : ℝ}

lemma cut (s : Large B n) {f : ℝ → ℝ}
    (h : ∀ t,t ∉ Icc 0 (Ky.width B n) → f t=0) :
    (∫ t in Icc (0:ℝ) 1,f t) = ∫ t in Icc 0 (Ky.width B n),f t := by
  rw [←zero_extend_int measurableSet_Icc h]
  apply Eq.symm
  apply zero_extend_int measurableSet_Icc
  exact fun t ht => h t (fun ht' => ht ⟨ht'.1,ht'.2.trans (by linarith only [s.short])⟩)

lemma diag_column (s : Large B n) (u : Wave n) :
    |⟪toL2 (Charge.column u.f),atPos B u (last n)⟫| ≤
      Ky.width B n*√(freq n) := by
  have hf := seed_fit s u
  rw [seed_vector,vector_eq hf,Bridge.column_form _ hf,←show u.raw=extSimplex u.f from rfl,hf.dot_marg u.good,
    cut s (f:=fun t => dot (row (seed B u) t) u.raw) (by
      intro t ht
      have hx := not_ne_iff.mp (mt (win_cut s) ht)
      simp only [seed_row,dot,seedRow,hx,zero_mul,integral_zero])]
  have hi : IntegrableOn (fun t => dot (row (seed B u) t) u.raw) (Icc 0 (Ky.width B n)) :=
    (((Plane.rows hf).dot2 (Plane.const u.good)).comp
      (u:=fun x : ℝ => (x,0)) (by fun_prop)).intervalInt _ _
  refine (abs_integral_le_integral_abs).trans ?_
  have h := integrableOn_const (C:=√(freq n)) (μ:=volume)
    (isCompact_Icc (a:=0) (b:=Ky.width B n)).measure_lt_top.ne
  refine le_trans (setIntegral_mono_on hi.integrable.abs h measurableSet_Icc ?_) ?_
  · intro t ht
    have he := vector_cs (hf.row_unit t) u.good
    rw [u.norm,sqrt_one,mul_one] at he
    refine he.trans (sqrt_le_sqrt ?_)
    rw [←dot_self,seed_row_inner s,real_inner_self_eq_norm_sq,u.unit,one_pow,mul_one]
    refine (mul_le_of_le_one_right (sq_nonneg _) (power_range s ht le_rfl).2).trans ?_
    have hh := pow_le_pow_left₀ (win_limits B n t).1 (win_limits B n t).2 2
    rwa [sq_sqrt (freq_pos n).le] at hh
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal s.pos.le]

lemma other_row (B : ℝ) (u : Wave n) (t : ℝ) (X : Vec (n+2)) :
    row (marginal (place B u (penult n))) t X =
      ∫ r, win B n t*u.raw (putEnd ((1-t)⁻¹*r) ((1-t)⁻¹ • X)) := by
  rw [←line_two B u 0 t X]
  simp only [last,twin,putEnd,line_last,row,slice]

lemma other_pair (s : Large B n) (u : Wave n) (ht : t ∈ Icc 0 (Ky.width B n)) :
    dim n/√(freq n)*dot (row (marginal (place B u (penult n))) t) (row u.raw t) =
      (1-t)*Ky.weight B n t*dot (pull u t) u.focus := by
  have hp : 0 < 1-t := by linarith only [ht.2,s.short]
  have h (X : Vec (n+2)) :
      row (marginal (place B u (penult n))) t ((1-t) • X) =
        win B n t*((1-t)*marginal u.raw X) := by
    have he := swap_marginal B u 0 t ((1-t) • X) hp
    rw [inv_smul_smul₀ hp.ne'] at he
    simp only [last,twin,putEnd,line_last] at he
    exact he
  rw [dot,scale_integral hp,dot_comm (pull u t),pull_at s u ht,dot,Ky.weight]
  simp only [h,Wave.focus,rescaled,mul_assoc,integral_const_mul]
  ring

lemma other_column (s : Large B n) (u : Wave n) :
    dim n/√(freq n)*⟪toL2 (Charge.column u.f),atPos B u (penult n)⟫ =
    ∫ t in Icc 0 (Ky.width B n),(1-t)*Ky.weight B n t*dot (pull u t) u.focus := by
  have hf := place_fit s u (penult n)
  rw [atPos,vector_eq hf,Bridge.column_form _ hf,←show u.raw=extSimplex u.f from rfl,hf.marg.dot_rows u.good.toBFn,
    cut s (f:=fun t => dot (row (marginal (place B u (penult n))) t) (row u.raw t)) (by
      intro t ht
      have hx := not_ne_iff.mp (mt (win_cut s) ht)
      simp only [dot,other_row,hx,zero_mul,integral_zero]),←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc (fun _ ht => other_pair s u ht)

end
end XorOpenProblems.Transition
