module

public import WaveSpace

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Finitely many linear tests leave the threshold form nonnegative. -/
variable {n : ℕ}

lemma all_tests (n k : ℕ) (a : ℝ) :
    ∃ W : Set (L2Simplex (n+2)), W.Finite ∧ ∀ f,Kills W f →
      smallAt n k f ∧ ∀ i,smallAt n k (f-band i a f) := by
  obtain ⟨S,hS,hc⟩ := smallAt_finite n k
  let X := fun i : Fin (n+2) => (fun v => v-band i a v) '' S
  have hx : (⋃ i, X i).Finite := Set.finite_iUnion (fun i => hS.image _)
  refine ⟨S ∪ ⋃ i, X i, hS.union hx,fun f hf =>
      ⟨hc _ (fun v hv => hf v (Or.inl hv)),fun i => hc _ ?_⟩⟩
  intro v hv
  rw [inner_sub_right,←band_symm,←inner_sub_left]
  exact hf _ (Or.inr (Set.mem_iUnion.mpr ⟨i,v,hv,rfl⟩))

theorem finite_defect (n : ℕ) :
    ∃ U : Submodule ℝ (L2Simplex (n+3)), FiniteDimensional ℝ ↥(Uᗮ) ∧
      ∀ f ∈ U, 0 ≤ form (n+2) f f := by
  obtain ⟨v,hpos,he,hl,hn,hg⟩ :=
    maximizer_continuous_pos_lipschitz (n+1) (units _) (units_pos _)
  have hv : Smooth v := hl
  have hE : A_u_C (units _) v = Mk_val (n+2) • v := he
  obtain ⟨C,hC,hpair⟩ := cross_costs hv
  obtain ⟨L,hL,hcost⟩ := lift_costs hv hE
  have hm := (Mk_val_nonneg (n+1)).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self _))
  have hB : 0 < baseCost v := mul_pos hm (halfMass_pos hpos)
  have hg' : 0 < gap n := by
    rw [gap_eq]
    exact sub_pos.mpr (lambda2_lt_M_var (units_pos _))
  let g := spread (n+1) (gap n)
  have hs : 0 < g := spread_pos _ hg'
  let d : ℝ := ↑(n+3:ℕ)
  let B := 4*diagCost v+2*d*C+g*d*L
  have hbn : 0 ≤ B := by
    have hd : 0 < d := by unfold d;positivity
    have hw := diagCost_nonneg v
    unfold B
    positivity
  have hh : 0 < min (1/4) (baseCost v/(B+1)) :=
    lt_min (by norm_num) (div_pos hB (by positivity))
  obtain ⟨k,a,ha,ha',ha₀,hscale,hsmall⟩ := choose_scale (n+1) hg' hh
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha₀
  have hlim : B*a ≤ baseCost v := by
    have hx := (le_div_iff₀ (by positivity : 0 < B+1)).mp ha₂
    linarith
  obtain ⟨W,hW,hw⟩ := all_tests (n+1) k a
  refine ⟨lifted a v ⊔ normal a v W,finite_complement ha _ hW,?_⟩
  intro f hf
  obtain ⟨z,hz,r,hr,hf⟩ := Submodule.mem_sup.mp hf
  obtain ⟨p,hp,h₀,rfl⟩ := hz
  obtain ⟨hc,hx⟩ := hw r hr.2
  have hbr := (threshold_control k ha ha' hg' hscale hsmall r hc hx
    (free_control hn hg hr.1)).2
  rw [← hf]
  exact total_nonneg ha ha₁ hC hpair hcost hs hlim r hbr p hp h₀

lemma on_closure {U : Submodule ℝ (L2Simplex (n+1))}
    (h : ∀ f ∈ U,0 ≤ form n f f) :
    ∀ f ∈ U.topologicalClosure,0 ≤ form n f f := by
  have hc : Continuous (fun f => form n f f) := by
    unfold form
    fun_prop
  have ht : IsClosed {f | 0 ≤ form n f f} := isClosed_le continuous_const hc
  intro f hf
  have hs : closure (U : Set (L2Simplex (n+1))) ⊆ {f | 0 ≤ form n f f} :=
    closure_minimal (fun x hx => h x hx) ht
  exact hs (by rw [← Submodule.topologicalClosure_coe];exact hf)

end
end XorOpenProblems.Count

