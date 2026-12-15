module

public import LadderCellCost

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The complementary contribution is precisely the marginal of
the next hard sector. -/
variable {n j k : ℕ} {T a η w b : ℝ} {F : Vec (n+1) → ℝ}
    {X : Vec j}

lemma hard_range (hf : Test T F) (e : Layout j k n) (hx : X ∈ hard j a) (t : ℝ) :
    parts a F (j+1) (Rates.join t X) =
    (Icc a T).indicator
      (fun u => √((n+1).choose (j+1):ℝ)*normAt a e F X u) t := by
  by_cases h : t ∈ Icc a T
  · rw [indicator_of_mem h,parts_eq hf.sym (addLeft e) (hard_join.mpr ⟨h.1,hx⟩)]
    simp only [normAt,lengthAt,lineAt,add_left]
  rw [indicator_of_notMem h]
  by_contra hn
  have h₁ := (hard_join.mp (parts_big hn)).1
  obtain ⟨k',e',Z,hz,hv⟩ := parts_witness hf.sym hn
  have he := hf.supp _ hv
  have h₂ := (Finset.single_le_sum (f:=pack e' (Rates.join t X) Z)
    (fun i _ => he.1 i) (Finset.mem_univ (e' (.inl 0)))).trans he.2
  simp only [pack_left,Rates.join,Fin.insertNth_apply_same] at h₂
  exact h ⟨h₁,h₂⟩

lemma paid_hard (hf : Test T F) (e : Layout j k n) (hx : X ∈ hard j a) :
    √((↑(n+1:ℕ):ℝ)*n.choose j)*(∫ t in Icc a T,normAt a e F X t) =
    remove (parts a F) j X := by
  rw [remove,marginal]
  simp_rw [row_join (parts_sym hf.sym a (j+1)),hard_range hf e hx]
  rw [integral_indicator measurableSet_Icc,integral_const_mul,
    binom_hard,sqrt_mul (by positivity),mul_assoc]

lemma all_cost (hf : Test T F) (e : Layout j k n) (hx : X ∈ hard j a) :
    √(↑(n+1:ℕ):ℝ)*parts a (marginal F) j X ≤
    √((↑(n+1:ℕ):ℝ)*n.choose j)*(∫ t in Icc 0 T,normAt a e F X t) := by
  rw [parts_eq hf.marg.sym e hx,sqrt_mul (by positivity),←mul_assoc]
  simp_rw [hf.toFit.marg_eq,row_join hf.sym]
  exact mul_le_mul_of_nonneg_left
    (marginal_length (lineAt_bdd hf.toBFn e X) T (volume.restrict (soft k a))) (by positivity)

lemma collapse_point (hf : Windowed T a η w F) (ha : 0 < a) (hat : a ≤ T)
    (hb : 0 < b) (hb' : (↑(n+1:ℕ):ℝ)*b = 1) (hj : j ≤ n) (X : Vec j) :
    √(↑(n+1:ℕ):ℝ)*parts a (marginal F) j X ≤
    along (softPrice a b w) (parts a F) (remove (parts a F)) j X := by
  by_cases hx : X ∈ hard j a
  · let e := layout (Nat.add_sub_of_le hj)
    refine (all_cost hf.toTest e hx).trans ?_
    rw [(normAt_bdd hf.toBFn a e X).join ha.le hat,mul_add,paid_hard hf.toTest e hx,along]
    exact add_le_add_left (paid_small hf ha e hx hb hb') _
  have h₀ : parts a (marginal F) j X = 0 := not_ne_iff.mp (mt parts_big hx)
  have h₁ : parts a F j X = 0 := not_ne_iff.mp (mt parts_big hx)
  rw [h₀,mul_zero,along,h₁,mul_zero,zero_add,remove]
  exact mul_nonneg (sqrt_nonneg _) (integral_nonneg fun _ => parts_pos _ _ _ _)

lemma size_partial {R : ℝ} {U : Profile} (hu : Sectors a R U) (N : ℕ) :
    ∑ j ∈ Finset.range N,mass (U j) ≤ size U := by
  obtain ⟨m,h⟩ := hu.limit
  have he : R < (↑(max m N):ℝ)*a := h.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (le_max_left _ _)) hu.cutoff.le)
  rw [hu.size_range he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
    (fun _ _ _ => mass_pos _)

theorem collapse (hf : Windowed T a η w F) (ha : 0 < a) (hat : a ≤ T) (he : 0 < η)
    (hb : 0 < b) (hb' : (↑(n+1:ℕ):ℝ)*b = 1) :
    (↑(n+1:ℕ):ℝ)*mass (marginal F) ≤
    size (along (softPrice a b w) (parts a F) (remove (parts a F))) := by
  have hu := windowed_parts hf ha he
  have hh : 0 ≤ softPrice a b w := by
    have h₁ := price_nn ha.le hb
    have h₂ := hf.index.1
    unfold softPrice;positivity
  have hv := hu.add hu.del hh
  have hg := parts_sectors hf.toTest.marg ha (ha.trans_le hat)
    (fun x hx => (hf.toTest.marg.supp x hx).2.trans (le_add_of_nonneg_right (spent_pos a x)))
  rw [parts_range hf.toTest.marg a,Finset.mul_sum]
  refine le_trans ?_ (size_partial hv (n+1))
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mass,← integral_const_mul,mass]
  refine integral_mono ((hg.level j).toFit.square.const_mul _) (hv.level j).toFit.square ?_
  intro X
  have hx := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (parts_pos _ _ _ _))
    (collapse_point hf ha hat hb hb' hj' X) 2
  rwa [mul_pow,sq_sqrt (by positivity)] at hx

end
end XorOpenProblems.Ladder
