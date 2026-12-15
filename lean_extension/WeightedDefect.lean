module

public import WeightedSum
public import WeightedBand

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The common form is nonnegative on a subspace of finite codimension.
The gap and the Lipschitz constants need not be uniform in the dimension. -/
open Finset

lemma min_positive {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (h : ∀ i,0 < f i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i,b ≤ f i := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨f i,h i,fun j => hi j (mem_univ j)⟩

variable {n : ℕ}

theorem finite_defect {u : Fin (n+3) → ℝ} (hu : ∀ i,0 < u i) :
    ∃ U : Submodule ℝ (L2Simplex (n+3)), FiniteDimensional ℝ ↥(Uᗮ) ∧
      ∀ f ∈ U, 0 ≤ form u (B_const u) f f := by
  have hd (i : Fin (n+3)) : ∀ j,0 < delWeight u i j := fun _ => hu _
  choose v hpos he hl hn hg using
    (fun i => maximizer_continuous_pos_lipschitz (n+1) (delWeight u i) (hd i))
  have hv (i) : Smooth (v i) := hl i
  obtain ⟨C,hC,hpair⟩ := cross_costs u (B_const u) hv
  obtain ⟨L,hL,hcost⟩ := lift_costs hv he
  have hm : 0 < B_const u :=
    (Marked.cost_pos (hd 0)).trans_le (M_var_delWeight_le_B_const _ _)
  obtain ⟨b,hb,hbase⟩ := min_positive (fun i => M_var (delWeight u i)*halfMass (v i))
    (fun i => mul_pos (Marked.cost_pos (hd i)) (halfMass_pos (hpos i)))
  obtain ⟨g,hg₀,hgap⟩ := min_positive (fun i => spectralGap (hd i))
    (fun i => (spectralGap_pos (hd i)).1)
  have hs := spread_pos hm hg₀
  let D := ∑ i,u i*4*diagCost (v i)
  have hD₀ (i) : 0 ≤ u i*4*diagCost (v i) :=
    mul_nonneg (mul_nonneg (hu i).le (by norm_num)) (diagCost_nonneg _)
  have hD (i) : u i*4*diagCost (v i) ≤ D :=
    single_le_sum (f:=fun i => u i*4*diagCost (v i)) (fun i _ => hD₀ i) (mem_univ i)
  let d : ℝ := ↑(n+3:ℕ)
  let B := D+2*d*C+spread u g*d*L
  have hbn : 0 ≤ B := by
    have hd' : 0 < d := by unfold d;positivity
    have hD' : 0 ≤ D := sum_nonneg (fun i _ => hD₀ i)
    unfold B
    positivity
  have hh : 0 < min (1/4) (b/(B+1)) := lt_min (by norm_num) (div_pos hb (by positivity))
  obtain ⟨k,a,ha,ha',ha₀,hscale,hsmall⟩ := choose_scale u hg₀ hh
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha₀
  have hlim : B*a ≤ b := by
    have hx := (le_div_iff₀ (by positivity : 0 < B+1)).mp ha₂
    linarith
  obtain ⟨W,hW,hw⟩ := all_tests hm k a
  refine ⟨lifted a v ⊔ normal a v W,finite_complement ha _ hW,?_⟩
  intro f hf
  obtain ⟨z,hz,r,hr,hf⟩ := Submodule.mem_sup.mp hf
  obtain ⟨p,hp,h₀,rfl⟩ := hz
  obtain ⟨hc,hx⟩ := hw r hr.2
  have hbr := (threshold_control hu hm k ha ha' hg₀ hscale hsmall r hc hx
    (free_control hu hn hg hgap hr.1)).2
  rw [← hf]
  exact total_nonneg hu hbase hD ha ha₁ hC hpair hcost hs hlim r hr.1 hbr p hp h₀

lemma on_closure {u : Fin (n+1) → ℝ} {m : ℝ} {U : Submodule ℝ (L2Simplex (n+1))}
    (h : ∀ f ∈ U,0 ≤ form u m f f) :
    ∀ f ∈ U.topologicalClosure,0 ≤ form u m f f := by
  have hc : Continuous (fun f => form u m f f) := by
    unfold form
    fun_prop
  have ht : IsClosed {f | 0 ≤ form u m f f} := isClosed_le continuous_const hc
  intro f hf
  have hs : closure (U : Set (L2Simplex (n+1))) ⊆ {f | 0 ≤ form u m f f} :=
    closure_minimal (fun x hx => h x hx) ht
  exact hs (by rw [← Submodule.topologicalClosure_coe];exact hf)

end
end XorOpenProblems.Weighted
