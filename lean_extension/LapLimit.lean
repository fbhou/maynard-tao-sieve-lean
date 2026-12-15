module

public import LapSquare

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Remove the cutoff after summing over all sector indices. -/
variable {z : ℝ}

lemma square_cut : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.pow 2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact pow_pos ht 2

lemma moment_limit (hz : 0 < z) (k : ℕ) :
    Tendsto (fun η => higher (η^2) z k) (𝓝[>] 0) (𝓝 (moment z k)) :=
  (mu_limit hz k).comp square_cut

lemma L_limit (hz : 0 < z) (k : ℕ) :
    Tendsto (fun η => L (higher (η^2) z) k) (𝓝[>] 0) (𝓝 (L (moment z) k)) := by
  unfold L
  split_ifs
  · exact tendsto_const_nhds
  · exact moment_limit hz _
  · exact ((moment_limit hz _).pow _).add (moment_limit hz _)

lemma drag_limit (hz : 0 < z) (k : ℕ) :
    Tendsto (fun η => drag (higher (η^2) z) k) (𝓝[>] 0) (𝓝 (drag (moment z) k)) := by
  unfold drag
  split_ifs
  · exact tendsto_const_nhds
  · exact moment_limit hz _
  · exact (((moment_limit hz _).const_mul 2).mul (moment_limit hz _)).add (moment_limit hz _)

lemma entry_limit (hz : 0 < z) (c : ℝ) (i j : Key) :
    Tendsto (fun η => entry z (1+logTerm (η^2) z-c-7*η) (higher (η^2) z) i j)
      (𝓝[>] 0) (𝓝 (entry z (1-eulerMascheroniConstant-c-log z) (moment z) i j)) := by
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc := ((((total_log hz).comp square_cut).const_add 1).sub_const c).sub (h₀.const_mul 7)
  rw [mul_zero,sub_zero,show 1+(-eulerMascheroniConstant-log z)-c =
      1-eulerMascheroniConstant-c-log z by ring] at hc
  have hg : Tendsto (fun η => gramEntry z (higher (η^2) z) i j)
      (𝓝[>] 0) (𝓝 (gramEntry z (moment z) i j)) :=
    (L_limit hz _).const_mul _
  have hr : Tendsto (fun η => radiusEntry z (higher (η^2) z) i j)
      (𝓝[>] 0) (𝓝 (radiusEntry z (moment z) i j)) :=
    ((L_limit hz _).const_mul _).add ((drag_limit hz _).const_mul _)
  have he : Tendsto (fun η => edgeEntry z (higher (η^2) z) i j)
      (𝓝[>] 0) (𝓝 (edgeEntry z (moment z) i j)) := by
    unfold edgeEntry
    refine (((L_limit hz j.2).const_mul _).mul (moment_limit hz 1)).add ?_
    apply tendsto_finsetSum
    intro k _
    exact ((((L_limit hz _).mul (moment_limit hz k)).add
      (((L_limit hz j.2).mul (moment_limit hz (k+2))).const_mul _)).const_mul _).const_mul _
  exact ((hc.mul hg).sub hr).add (he.const_mul 2)

namespace Pencil
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (b : Pencil ι)

def limit (c z : ℝ) :=
  exp (z*log z)*b.form (entry z (1-eulerMascheroniConstant-c-log z) (moment z))

lemma finite_limit (hz : 0 < z) (c : ℝ) :
    Tendsto (fun η => b.finite η c z) (𝓝[>] 0) (𝓝 (b.limit c z)) :=
  ((normalizer_limit hz).comp square_cut).mul (b.form_limit
    (F:=fun η => entry z (1+logTerm (η^2) z-c-7*η) (higher (η^2) z))
    (fun i j _ _ => entry_limit hz c i j))

theorem test {c : ℝ} (hc : sieveConstant ≤ c)
    (w r : κ → ℝ) (hr : ∀ i,0 < r i) :
    mix w r (b.limit c) ≤ 0 := by
  apply le_of_tendsto (mix_limit w r hr (F:=fun η => b.finite η c)
    (fun _ hz => b.finite_limit hz c))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with η he he'
  exact b.mixed_finite he (le_of_lt he') hc w r hr

end Pencil

end
end XorOpenProblems.Laplace
