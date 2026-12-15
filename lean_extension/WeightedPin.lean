module

public import WeightedCore

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Orthogonality is imposed separately at each coordinate. The
ground state of each deletion is computed with its actual weights. -/
variable {n : ℕ} {a : ℝ} {p : ℝ → ℝ}

def Free (a : ℝ) (v : Fin (n+1) → CSimplex n) (r : L2Simplex (n+1)) :=
  ∀ (i : Fin (n+1)) (p : ℝ → ℝ) (hp : Local a p), ⟪wave i (v i) hp.toBFn,r⟫ = 0

lemma free_band {v : Fin (n+1) → CSimplex n} {r : L2Simplex (n+1)}
    (hr : Free a v r) (i : Fin (n+1)) (hp : BFn p) :
    ⟪wave i (v i) hp,band i a r⟫ = 0 := by
  have hq : Local a ((Icc (0:ℝ) a).indicator p) :=
    ⟨hp.cut measurableSet_Icc,fun _ h => Set.mem_of_indicator_ne_zero h⟩
  have he : band i a (wave i (v i) hp) = wave i (v i) hq.toBFn := by
    apply Lp.ext
    filter_upwards [band_ae i a (wave i (v i) hp),wave_ae i (v i) hp,wave_ae i (v i) hq.toBFn,
      ae_restrict_mem (simplex_measurableSet _)] with x hx h₁ h₂ hm
    rw [hx,h₁,h₂,atom,atom,ShortFiber.cut]
    split
    · rename_i h
      rw [indicator_of_mem (show x i ∈ Icc (0:ℝ) a from ⟨hm.1 i,h⟩),one_mul]
    · rename_i h
      rw [indicator_of_notMem (show x i ∉ Icc (0:ℝ) a from fun hz => h hz.2),zero_mul,zero_mul]
  rw [←band_symm,he]
  exact hr i _ hq

theorem free_pin {v : Fin (n+1) → CSimplex n} {r : L2Simplex (n+1)} (hr : Free a v r)
    (i : Fin (n+1)) : pin i (v i) (band i a r) =ᵐ[volume] 0 := by
  let f := band i a r
  let p := fun t => if 0 ≤ pin i (v i) f t then (1:ℝ) else -1
  have hp : BFn p := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const (pin_meas i (v i) f))
      measurable_const measurable_const,1,zero_le_one,?_⟩
    intro t
    unfold p
    split <;> norm_num
  have he := free_band hr i hp
  rw [wave_pair] at he
  have hv : (fun t => p t*pin i (v i) f t) = fun t => |pin i (v i) f t| := by
    ext t
    unfold p
    split
    · rename_i ht
      rw [one_mul,abs_of_nonneg ht]
    · rename_i ht
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge ht)]
  change (∫ t, p t*pin i (v i) f t) = 0 at he
  rw [hv] at he
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (pin_int i (v i) f).abs).mp he
  filter_upwards [h] with t ht
  exact abs_eq_zero.mp ht


lemma core_sliced (u : Fin (n+2) → ℝ) (i : Fin (n+2)) (f : L2Simplex (n+2)) :
    ⟪f,T_del u i f⟫ =
      ∫ t : ℝ, ∑ j,delWeight u i j * energy j (slice i (onSimplex (n+2) f) t) := by
  let h := trial_ext f
  rw [core_sum,inner_sum,Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Fin.sum_univ_succAbove (fun j => ⟪f,u j • A_op j f⟫) i,add_sub_cancel_left,
    integral_finsetSum _ (fun j _ => (slice_energy_int h i j).const_mul (delWeight u i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,real_inner_smul_right,← slice_energy h i j,h.energy_eq,trial_ext_back]
  rfl

lemma on_prev {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) {v : CSimplex (n+2)}
    (hn : toL2 v ≠ 0) (he : A_u u (toL2 v) = M_var u • toL2 v)
    {F : Vec (n+2) → ℝ} (hF : Trial F) (ho : (∫ y,extSimplex v y*F y) = 0) :
    (∑ j, u j * energy j F) ≤ lambda2 hu * ∫ y,F y^2 := by
  have ht := (Fhat_spec hu).2.2
  obtain ⟨c,hc⟩ := maximizer_unique hu hn ht he
  have hh : ⟪toL2 v,hF.lift⟫ = 0 := by
    rw [L2Simplex.inner_eq_integral_onSimplex,←ho]
    exact integral_congr_ae ((Face.ext_ae v).mul (trial_raw_ae hF))
  have hz := Marked.loss_perp hu hF.lift
  rw [hc,real_inner_smul_right,real_inner_comm (toL2 v) hF.lift,
    hh,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,spectralGap] at hz
  change qForm u F ≤ _
  rw [Marked.raw_form hF,← hF.norm]
  linarith only [hz]

lemma free_control {u : Fin (n+3) → ℝ} (hu : ∀ i,0 < u i)
    {v : Fin (n+3) → CSimplex (n+2)} (hn : ∀ i,toL2 (v i) ≠ 0)
    (he : ∀ i,A_u (delWeight u i) (toL2 (v i)) = M_var (delWeight u i) • toL2 (v i))
    {g : ℝ} (hg : ∀ i, g ≤ spectralGap (u:=delWeight u i) (fun j => hu (i.succAbove j)))
    {r : L2Simplex (n+3)} (hr : Free a v r) (i : Fin (n+3)) :
    g * ‖band i a r‖^2 ≤
       B_const u * ‖band i a r‖^2 - ⟪band i a r,T_del u i (band i a r)⟫ := by
  let f := band i a r
  have ht := trial_ext f
  have hv : ∀ j, 0 < delWeight u i j := fun j => hu _
  have hx : ⟪f,T_del u i f⟫ ≤ lambda2 hv * ‖f‖^2 := by
    rw [core_sliced,← L2Simplex.I_func_eq_norm_sq,I_func,
      slice_integral i ht.sq,← integral_const_mul]
    have hi := integrable_finsetSum Finset.univ (fun j _ =>
      (slice_energy_int ht i j).const_mul (delWeight u i j))
    refine integral_mono_ae hi ((slice_integrable i ht.sq).integral_prod_left.const_mul _) ?_
    filter_upwards [ht.slice_ae i,free_pin hr i] with t h₁ h₂
    exact on_prev hv (hn i) (he i) h₁ h₂
  have h : g ≤ M_var (delWeight u i) - lambda2 hv := hg i
  change g*‖f‖^2 ≤ B_const u*‖f‖^2 - ⟪f,T_del u i f⟫
  linarith only [hx,mul_le_mul_of_nonneg_right h (sq_nonneg ‖f‖),
    mul_le_mul_of_nonneg_right (M_var_delWeight_le_B_const u i) (sq_nonneg ‖f‖)]

end
end XorOpenProblems.Weighted
