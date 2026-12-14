module

public import MaynardTaoAnalytic.FockBalance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Choose a single pointwise symmetric and radially decreasing
representative of the normalized top vector. -/
open Set
variable {n : ℕ}

structure Ground (n : ℕ) where
  v : L2Simplex (n+1)
  unit : ‖v‖ = 1
  eig : A_u (fun _ => 1) v = Mk_val (n+1) • v
  raw : Vec (n+1) → ℝ
  ae : (v : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] raw
  meas : Measurable raw
  bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, raw x ≤ B
  pos : ∀ x, 0 ≤ raw x
  off : ∀ x, x ∉ simplex (n+1) → raw x = 0
  dec : ∀ x, ∀ r ∈ Icc (0:ℝ) 1, raw x ≤ raw (r • x)
  symm : ∀ x, ∀ σ : Equiv.Perm (Fin (n+1)), raw (x ∘ σ) = raw x

lemma T_congr (i : Fin (n+1)) {f g : Vec (n+1) → ℝ} (h : f =ᵐ[μSimplex (n+1)] g) :
    T_op i f =ᵐ[volume] T_op i g := by
  have h' : onSimplex (n+1) f =ᵐ[volume] onSimplex (n+1) g := by
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp h] with x hx
    by_cases he : x ∈ simplex (n+1) <;> simp [onSimplex,he,hx]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hp : ∀ᵐ p : ℝ × Vec n ∂(volume.prod volume),
      onSimplex (n+1) f (e.symm p) = onSimplex (n+1) g (e.symm p) := by
    rw [← Measure.volume_eq_prod]
    exact hmp.quasiMeasurePreserving.ae h'
  have hs : ∀ᵐ p : Vec n × ℝ ∂(volume.prod volume),
      onSimplex (n+1) f (i.insertNth p.2 p.1) = onSimplex (n+1) g (i.insertNth p.2 p.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with y hy
  exact integral_congr_ae hy

theorem ground_exists (n : ℕ) : Nonempty (Ground n) := by
  obtain ⟨f,B,hm,hb,hoff,hd,hI,hJ⟩ := exists_radially_decreasing_maximizer n
  have hl : MemLp f 2 (μSimplex (n+1)) := by
    refine MemLp.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2
  let v := hl.toLp f
  have ha : (v : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] f := MemLp.coeFn_toLp hl
  have hv : ‖v‖ = 1 := by
    have he : ‖v‖^2 = 1 := by
      rw [← L2Simplex.I_func_eq_norm_sq,← hI]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp ha] with x hx
      by_cases he : x ∈ simplex (n+1) <;> simp [onSimplex,he,hx,hoff]
    nlinarith [norm_nonneg v]
  have hev : A_u (fun _ => 1) v = M_var (fun _ : Fin (n+1) => 1) • v := by
    rw [← eigen_of_maximizer,inner_A_u_self,hv,one_pow,mul_one,← hJ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    apply integral_congr_ae
    filter_upwards [T_congr i ha] with x hx
    exact congrArg (fun z : ℝ => z^2) hx
  have hnon : 0 ≤ᵐ[μSimplex (n+1)] (v : Vec (n+1) → ℝ) := by
    filter_upwards [ha] with x hx
    rw [hx];exact (hb x).1
  let P := Equiv.Perm (Fin (n+1))
  let c : ℝ := Fintype.card P
  have hc : 0 < c := by unfold c P; positivity
  let F (x : Vec (n+1)) := (∑ σ : Equiv.Perm (Fin (n+1)),f (x ∘ σ))/c
  have hs (σ : Equiv.Perm (Fin (n+1))) :
      ∀ᵐ x ∂μSimplex (n+1), f (x ∘ σ) = v x := by
    have hp := maximizer_perm_invariant (u := fun _ => (1:ℝ)) (σ := σ)
      (fun _ => zero_lt_one) rfl (norm_ne_zero_iff.mp (by rw [hv];norm_num)) hnon hev
    have h' := permL2_ae_eq σ v
    rw [hp] at h'
    filter_upwards [h',(permL2_measurePreserving σ).quasiMeasurePreserving.ae ha] with x h₁ h₂
    exact h₂.symm.trans h₁.symm
  refine ⟨⟨v,hv,hev,F,?_,?_,⟨B,(hb 0).1.trans (hb 0).2,?_⟩,?_,?_,?_,?_⟩⟩
  · filter_upwards [eventually_all.mpr hs] with x hx
    unfold F
    rw [Finset.sum_congr rfl (fun σ _ => hx σ),Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ hc.ne').symm
  · unfold F
    exact (Finset.measurable_fun_sum _ fun σ _ => hm.comp (by fun_prop)).div_const _
  · intro x
    refine (div_le_iff₀ hc).mpr ?_
    have he := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (hb (x ∘ (σ : Equiv.Perm (Fin (n+1))))).2)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at he
    exact he
  · intro x
    exact div_nonneg (Finset.sum_nonneg fun σ _ => (hb _).1) hc.le
  · intro x hx
    unfold F
    rw [Finset.sum_eq_zero (fun σ _ => hoff _ (mt (simplex_perm_mem σ x).mp hx)),zero_div]
  · intro x r hr
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) hc.le
    by_cases hx : x ∘ σ ∈ simplex (n+1)
    · exact hd _ hx r hr
    · rw [hoff _ hx]; exact (hb _).1
  · intro x σ
    unfold F
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

end
end MaynardTaoAnalytic.Fock
