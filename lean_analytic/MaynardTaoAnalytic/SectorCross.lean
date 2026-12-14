module

public import MaynardTaoAnalytic.CellEnergy

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Line integration between disjoint count sectors. -/
open Set
variable {n : ℕ} {F G : Vec (n+1) → ℝ}

def form (F G : Vec (n+1) → ℝ) := ∑ i, ∫ x, F x*line i G x

lemma Trial.mixed (hf : Trial F) (hg : Trial G) (i : Fin (n+1)) :
    (∫ x, F x*line i G x) = ⟪hf.lift,A_op i hg.lift⟫ := by
  rw [L2.inner_def,← integral_indicator (simplex_measurableSet _)]
  apply integral_congr_ae
  have he := (ae_restrict_iff' (simplex_measurableSet _)).mp (hg.axis_ae i)
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp hf.ae,he] with x hx hy
  by_cases hm : x ∈ simplex (n+1)
  · rw [indicator_of_mem hm,Real.inner_apply,hx hm,hy hm]
  · rw [indicator_of_notMem hm,not_ne_iff.mp (mt (hf.supp x) hm),zero_mul]

lemma Trial.form_eq (hf : Trial F) (hg : Trial G) :
    form F G = ⟪hf.lift,A_u (fun _ => 1) hg.lift⟫ := by
  simp only [form,hf.mixed hg,A_u,sum_apply,one_smul,inner_sum]

lemma Trial.form_symm (hf : Trial F) (hg : Trial G) : form F G = form G F := by
  rw [hf.form_eq hg,hg.form_eq hf,real_inner_comm]
  exact A_u_isSymmetric _ _ _

def mass {r : ℕ} (F : Vec r → ℝ) := ∫ x,F x ^ 2
lemma mass_pos {r : ℕ} (F : Vec r → ℝ) : 0 ≤ mass F := integral_nonneg fun _ => sq_nonneg _

lemma Trial.short_support {d : ℝ} (hf : Trial F) (i : Fin (n+1))
    (hd : 0 ≤ d) (hs : ∀ x, F x ≠ 0 → x i ≤ d) : energy i F ≤ d*mass F := by
  have h₁ := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hf.int)
  have h₂ := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr (slice_integrable i hf.sq)
  rw [hf.energy_J,mass,slice_integral i hf.sq,integral_integral_swap (slice_integrable i hf.sq),
    ← integral_const_mul]
  refine integral_mono_ae (hf.J_int i) (h₂.integral_prod_left.const_mul d) ?_
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with y hy hy'
  rw [T_op,hf.extended]
  refine bochner_cauchy_schwarz_Icc hd ?_ hy hy'
  intro s h
  by_contra hn
  have hx := hs _ hn
  rw [Fin.insertNth_apply_same] at hx
  exact h ⟨((mem_simplex_insertNth i s y).mp (hf.supp _ hn)).2.1,hx⟩

lemma short_cross (hf : Trial F) (hg : Trial G) {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ i x t, F x ≠ 0 → G (Function.update x i t) ≠ 0 → x i ≤ d) (a : ℝ) :
    2*a*form F G ≤ a^2*(((n+1:ℕ):ℝ)*d)*mass F + Mk_val (n+1)*mass G := by
  have h (i : Fin (n+1)) :
      2*a*(∫ x,F x*line i G x) ≤ a^2*(d*mass F) + energy i G := by
    let S := {x : Vec (n+1) | x i ≤ d}
    let Y := S.indicator F
    have hy : Trial Y := hf.cut (measurableSet_le (measurable_pi_apply _) measurable_const)
    have he : (∫ x,F x*line i G x) = ∫ x,Y x*line i G x := by
      congr 1;ext x
      by_cases hx : x ∈ S
      · rw [show Y x = F x from indicator_of_mem hx _]
      have hz : Y x = 0 := indicator_of_notMem hx _
      by_cases h₀ : F x = 0
      · simp [hz,h₀]
      have h₁ (t : ℝ) : G (Function.update x i t) = 0 := by
        by_contra hne;exact hx (hs i x t h₀ hne)
      simp only [hz,line,h₁,integral_zero,mul_zero]
    have hm : mass Y ≤ mass F := by
      refine integral_mono hy.sq hf.sq fun x => ?_
      by_cases hx : x ∈ S
      · rw [show Y x = F x from indicator_of_mem hx _]
      · rw [show Y x = 0 from indicator_of_notMem hx _];simp [sq_nonneg]
    have hl := hy.short_support i hd (fun x h => by
      by_contra hx;exact h (indicator_of_notMem hx _))
    rw [he,hy.mixed hg i]
    have hu := ShortFiber.short_cs i hg.lift hy.lift a
    rw [← inner_A_op_self,← inner_A_op_self,← hy.energy_eq,← hg.energy_eq] at hu
    exact hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_left hm hd)) (sq_nonneg a)) _)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  have hu : ∑ i,energy i G ≤ Mk_val (n+1)*mass G := hg.total
  unfold form
  linarith

end
end MaynardTaoAnalytic.Empirical
