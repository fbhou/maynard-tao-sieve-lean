module

public import MaynardTaoAnalytic.WindowCost

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform logarithmic comparison for the next appended coordinate.
The length, entries and norm of the core are all quantified after the
error threshold is chosen. -/
open Set Topology

lemma choose_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ (4+log (1+K))/K < ε := by
  have hl : Tendsto (fun k : ℝ => log k/k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun k : ℝ => (4+log 2)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hc.add hl).eventually (Iio_mem_nhds (by linarith : 0+0 < ε)))).exists
  change (4+log 2)/K + log K/K < ε at h
  have hk : 0 < K := by linarith
  rw [← add_div] at h
  have he := Real.log_le_log (by positivity : 0 < 1+K) (show 1+K ≤ 2*K by linarith)
  rw [Real.log_mul (by norm_num) hk.ne'] at he
  exact ⟨K,hK,lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hk.le) h⟩

lemma small_cost {ε : ℝ} (hε : 0 < ε) :
    ∃ K η : ℝ,1 ≤ K ∧ 0 < η ∧ ∀ {m T D J d : ℝ},0 < m → 0 < D → T = m+D →
      0 < d → D/m ≤ η → d/D ≤ η → 0 ≤ excess T D J → excess T D J ≤ η →
      hi m D K ≤ 1 ∧ T/m * remainder K (excess T D J) (J/m^2) (d/D) ≤ ε := by
  obtain ⟨K,hK,hk⟩ := choose_cutoff hε
  have hk0 : 0 < K := by linarith
  let U := fun p : ℝ × ℝ × ℝ =>
    (1+p.1)*remainder K p.2.1 ((1+p.2.1)*(1+p.1)*p.1) p.2.2
  have hc : Continuous U := by unfold U remainder midLoss;fun_prop
  have hu : U (0,0,0) < ε := by simpa [U,remainder,midLoss] using hk
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto _).eventually (Iio_mem_nhds hu))
  let η := min (δ/2) (1/K)
  refine ⟨K,η,hK,by unfold η;positivity,?_⟩
  intro m T D J d hm hd ht hd' h₁ h₂ h₃ h₄
  constructor
  · have h' := h₁.trans (min_le_right _ _)
    unfold hi;rw [div_le_iff₀ hm]
    rw [div_le_div_iff₀ hm hk0] at h';linarith
  have hlt : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx : U (D/m,excess T D J,d/D) < ε := by
    apply h
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    simp only [Real.dist_eq,sub_zero,abs_of_nonneg h₃,abs_of_pos (div_pos hd hm),
      abs_of_pos (div_pos hd' hd),max_lt_iff]
    exact ⟨h₁.trans_lt hlt,h₄.trans_lt hlt,h₂.trans_lt hlt⟩
  have ht0 : 0 < T := by linarith
  have he : 1+D/m = T/m := by rw [ht,add_div,div_self hm.ne']
  have hj : (1+excess T D J)*(1+D/m)*(D/m) = J/m^2 := by
    rw [he,excess,add_sub_cancel];field_simp
  dsimp only [U] at hx
  rw [hj,he] at hx
  exact hx.le

variable {n : ℕ} {a : Fin (n+1) → ℝ} {B : ℝ}

lemma positive_snoc (ha : ∀ i,0 < a i) (hb : 0 < B) :
    ∀ i,0 < Fin.snoc (α:=fun _ => ℝ) a B i :=
  Fin.lastCases (by simpa using hb) (fun i => by simpa using ha i)

def lastJ (ha : ∀ i,0 < a i) (hb : 0 < B) :=
  B^2*J_func (Fin.last (n+1)) (Fhat (positive_snoc ha hb))

theorem reappend {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ,0 < η ∧ ∀ {k : ℕ} {v : Fin (k+1) → ℝ} {A b m T D d : ℝ}
      (ha : ∀ i,0 < v i) (hA : 0 < A),0 < b → m = M_var v → 0 < m →
      T = M_var (Fin.snoc v A) → D = T-m → 0 < D → 0 < d →
      M_var (Fin.snoc (Fin.snoc v A) b) ≤ T+d →
      D/m ≤ η → d/D ≤ η → excess T D (lastJ ha hA) ≤ η →
      log (D/d) ≤ T*(1/b-1/A) + T/A * excess T D (lastJ ha hA) + ε := by
  obtain ⟨K,η,hK,hη,h⟩ := small_cost hε
  refine ⟨η,hη,?_⟩
  intro k v A b m T D d ha hA hb hm hm0 ht hd hd0 hd' hM h₁ h₂ h₃
  obtain ⟨F,hf',he⟩ := weighted_model (positive_snoc ha hA)
  have hf : Model (Fin.snoc v A) T F := by rw [ht];exact hf'
  have hj : lastJ ha hA = J A F := by rw [lastJ,← he, hf.toFit.energy_last];rfl
  rw [hj] at h₃ ⊢
  have hr := hf.excess_nonneg hm hd hm0 hd0
  obtain ⟨hu,hl⟩ := h hm0 hd0 (by linarith : T = m+D) hd' h₁ h₂ hr h₃
  exact (hf.window_cost ht hA hm hd hm0 hd0 hd' hK hu hb hM).trans (add_le_add le_rfl hl)

end
end MaynardTaoAnalytic.Relative

