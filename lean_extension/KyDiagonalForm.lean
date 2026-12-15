module

public import KyBalance

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Diagonal terms, with the inserted positive operator retained as
a Gram matrix. -/
variable {n : ℕ} {B t : ℝ}

lemma seed_row_inner (s : Large B n) (u v : Wave n) (t : ℝ) :
    dot (row (seed B u) t) (row (seed B v) t) =
      win B n t^2*(1-t)^(n+3)*⟪u.vec,v.vec⟫ := by
  rw [seed_row,seed_row]
  by_cases ht : win B n t = 0
  · simp [dot,seedRow,ht]
  have h := win_cut s ht
  have hp : 0 < 1-t := by linarith only [s.short,h.2]
  rw [dot,scale_integral hp,←u.raw_inner,dot]
  simp only [seedRow,inv_smul_smul₀ hp.ne',mul_mul_mul_comm (win B n t) _ (win B n t),
    integral_const_mul,←sq]
  ring

lemma seed_pair_int (s : Large B n) (u : Wave n) {G : Vec (n+4) → ℝ} (hg : BFn G) :
    dot (seed B u) G =
      ∫ t in Icc 0 (width B n),dot (row (seed B u) t) (row G t) := by
  rw [dot,slice_integral (Fin.last _) ((seed_fit s u).prod hg)]
  apply zero_extend_int measurableSet_Icc
  intro t ht
  have h₀ := not_ne_iff.mp (mt (win_cut s) ht)
  simp only [seed_at,h₀,zero_mul,integral_zero]

lemma diagonal_pair (s : Large B n) (u v : Wave n) :
    ⟪atPos B u (last n),atPos B v (last n)⟫ = diag B n*⟪u.vec,v.vec⟫ := by
  rw [seed_vector,seed_vector,vector_dot (seed_fit s u) (seed_fit s v),
    seed_pair_int s u (seed_fit s v).toBFn,diag]
  simp_rw [seed_row_inner s,integral_mul_const]

lemma rate_row (u : Wave n) (G : Vec (n+4) → ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    row (fun X => rate u X*G X) t =
      fun Y => (u.lost+u.lam*t)*row G t Y := by
  ext Y
  simp only [row,slice,rate,last,Fin.insertNth_apply_same,clip_eq ht]

lemma rate_pair (s : Large B n) (u v : Wave n) :
    dot (seed B u) (fun X => rate u X*seed B v X) =
      (u.lost*diag B n+u.lam*extra B n)*⟪u.vec,v.vec⟫ := by
  have h₁ := (diag_cont B n).integrableOn_Icc (μ:=volume)
  have h₂ : ContinuousOn (fun x => x*(win B n x ^ 2 * (1-x)^(n+3))) (Icc 0 (width B n)) :=
    continuousOn_id.mul (diag_cont _ _)
  rw [seed_pair_int s u ((rate_bdd u).mul (seed_fit s v).toBFn),diag,extra,
    ←integral_const_mul u.lost,←integral_const_mul u.lam,
    ←integral_add (h₁.integrable.const_mul _) (h₂.integrableOn_Icc.integrable.const_mul _),
    ←integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  have hv : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,by linarith only [ht.2,s.short]⟩
  rw [rate_row u _ hv,dot_comm,dot_scale,dot_comm,seed_row_inner s]
  ring

theorem diagonal_form (s : Large B n) (u v : Wave n) :
    formVal (mid n) (atPos B u (last n)) (atPos B v (last n)) +
      ⟪penalty B u,penalty B v⟫ =
      (u.lost*diag B n+u.lam*extra B n)*⟪u.vec,v.vec⟫ := by
  rw [seed_vector,seed_vector,vector_energy (seed_fit s u) (seed_fit s v),
    seed_balance s u (seed_fit s v),adjust_dot (seed_fit s u) (seed_fit s v),
    penalty_pair s,rate_pair s,sub_add_cancel]

end
end XorOpenProblems.Ky
