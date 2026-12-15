module

public import KyTests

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

/-! The two neighboring tests are available at every active index,
including in the presence of multiplicities in the second level. -/

lemma top_wave (n : ℕ) :
    ∃ u : Wave n,u.lost = 0 ∧ u.vec = Fhat (units_pos (n+3)) := by
  let h := units_pos (n+3)
  have ht : Mk_val (n+2) < Mk_val (n+3) := Mk_val_strict_mono (Nat.lt_succ_self _)
  have he : A_u (units _) (Fhat h) = Mk_val (n+3) • Fhat h := (Fhat_spec h).2.2
  obtain ⟨f,hf⟩ := Low.continuous_eigen h ((boundary (n+1)).trans_lt ht) he
  have ha : Above (Mk_val (n+3)) f :=
    ⟨by rw [hf];exact (Fhat_spec h).1,by rw [hf];exact he,ht⟩
  exact ⟨⟨_,f,ha⟩,sub_self (mid n),hf⟩

lemma upper_pair (n : ℕ) : ∃ u v : Wave n,Active n → TopPair u v := by
  obtain ⟨u,hu,he⟩ := top_wave n
  by_cases hh : Active n
  · let h := units_pos (n+3)
    obtain ⟨z,hn,ho,hz,_⟩ := second_symmetric hh
    let z' := ‖z‖⁻¹ • z
    have hn' : ‖z'‖ = 1 := by
      rw [show z'=‖z‖⁻¹ • z from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    have hz' : A_u (units _) z' = second (n+1) • z' := by
      unfold z'
      rw [map_smul,hz,smul_comm]

    obtain ⟨f,hf⟩ := Low.continuous_eigen h ((boundary (n+1)).trans_lt hh) hz'
    have ha : Above (second (n+1)) f :=
      ⟨by rw [hf];exact hn',by rw [hf];exact hz',hh⟩
    let v : Wave n := ⟨_,f,ha⟩
    refine ⟨u,v,fun _ => ⟨hu,(gap_eq (n+1)).symm,?_⟩⟩
    rw [real_inner_comm,he,show v.vec=z' from hf,show z'=‖z‖⁻¹ • z from rfl,
      real_inner_smul_left,ho,mul_zero]
  exact ⟨u,u,fun h => (hh h).elim⟩

theorem comparison (B : ℝ) (hb : 1 ≤ B) : ComparisonReady B := by
  choose u v h using upper_pair
  have hp : ∀ᶠ n in indices,TopPair (u n) (v n) := active_indices.mono h
  refine ⟨fun n => tests B (u n) (v n),allowance B,approx_of_pairs hb u v hp,
    (allowance_zero B).mono_left within,?_⟩
  filter_upwards [hp,(large_eventually hb).filter_mono within] with n hn hs
  exact estimates_of_pair hs hn

theorem two_level : Variation.TwoLevel := assemble comparison

theorem curvature (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (↑(n+3:ℕ):ℝ)^2 *
        (2*(Mk_val (n+3)+second (n+1))-(Mk_val (n+2)+second n)-
          (Mk_val (n+4)+second (n+2))) ≤ 4+ε := by
  have h := (tendsto_add_atTop_nat 2).eventually
    (two_level (ε/2) (by positivity))
  filter_upwards [h] with n hn
  dsimp only [Variation.step] at hn
  rw [Variation.two_eq (n+2),Variation.two_eq (n+1),Variation.two_eq n] at hn
  push_cast at hn ⊢
  linarith only [hn]

theorem gap_change : Tendsto (fun n : ℕ =>
    (↑(n+1:ℕ):ℝ)*gamma (n+1)-n*gamma n) atTop (𝓝 0) :=
  Variation.gap_change two_level

theorem variation {M : ℕ → ℕ} {R : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop,n ≤ M n)
    (hR : 0 < R) (hM : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 R)) :
    limsup (fun N : ℕ => ∑ n ∈ Finset.Ico N (M N),
      ((↑(n+1:ℕ):ℝ)*gamma (n+1)-n*gamma n)^2) atTop ≤ 2*log R := by
  have h := Variation.variation_bound Variation.scaled_bounds two_level (by norm_num) hm hR hM
  rw [one_mul] at h
  exact h

theorem dyadic :
    limsup (fun N : ℕ => ∑ n ∈ Finset.Ico N (2*N),
      ((↑(n+1:ℕ):ℝ)*gamma (n+1)-n*gamma n)^2) atTop ≤ 2*log 2 :=
  Variation.dyadic two_level

end
end XorOpenProblems.Ky
