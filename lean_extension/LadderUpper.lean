module

public import LadderPressure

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

/-! Compress an exact optimizer to one hard profile of unit mass. -/
variable {n : ℕ} {T a R η w d : ℝ} {U V : Profile}

lemma along_stretch (r d : ℝ) (U V : Profile) :
    along d (stretch r U) (stretch r V) = stretch r (along d U V) := by
  ext j X
  unfold along stretch;ring

lemma normalized_trial (hu : Sectors a R U) (hs : 0 < size U)
    {C : ℝ} (hi : C*size U ≤ size (along d U (remove U))) :
    ∃ V,Sectors a R V ∧ size V = 1 ∧ C ≤ (d+prod V (remove V))^2+spread V := by
  let r := (√(size U))⁻¹
  have hv := hu.mul (show 0 ≤ r by unfold r;positivity)
  have he : size (stretch r U) = 1 := by
    rw [size_stretch,show r^2 = (size U)⁻¹ by unfold r;rw [inv_pow,sq_sqrt hs.le],
      inv_mul_cancel₀ hs.ne']
  refine ⟨_,hv,he,?_⟩
  have h : C ≤ size (along d (stretch r U) (remove (stretch r U))) := by
    have hh := mul_le_mul_of_nonneg_left hi (sq_nonneg r)
    rw [mul_left_comm,←size_stretch,he,mul_one] at hh
    rwa [remove_stretch,along_stretch,size_stretch]
  rw [size_along hv hv.del,he] at h
  unfold spread
  linarith only [h]

lemma pick_profile (ht : T = Mk_val n) (hn : 0 < n) (hp : 0 < T)
    (he : 0 < η) (hs : η ≤ 1) (ha : η^2 ≤ T) :
    ∃ R U, Sectors (η^2) R U ∧ size U = 1 ∧ R ≤ T+2*η ∧
      (1-2*η)*T^2 ≤
      (softPrice (η^2) (n:ℝ)⁻¹ (T+2*η-R)+prod U (remove U))^2+spread U := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha' := pow_pos he 2
  have hq : η^2 ≤ η := pow_le_of_le_one he.le hs (by decide)
  obtain ⟨w,F,hf⟩ := select_window ht hp ha' hq
  have hu := windowed_parts hf ha' he
  have hc := collapse hf ha' ha he (b:=((n+1:ℕ):ℝ)⁻¹) (by positivity) (mul_inv_cancel₀ (by positivity))
  have h := hf.strong.trans (mul_le_mul_of_nonneg_left hc he.le)
  have hm := parts_size hf.toTest (η^2)
  have hl : 0 < size (parts (η^2) F) := hm.symm ▸ hf.live
  have hi : (1-2*η)*T^2*size (parts (η^2) F) ≤
      size (along (softPrice (η^2) (↑(n+1:ℕ):ℝ)⁻¹ w)
        (parts (η^2) F) (remove (parts (η^2) F))) := by
    apply (mul_le_mul_iff_right₀ he).mp
    rw [hm]
    linarith only [h]
  obtain ⟨V,hv,h₁,h₂⟩ := normalized_trial hu hl hi
  refine ⟨_,V,hv,h₁,sub_le_self _ hf.index.1,?_⟩
  rwa [sub_sub_cancel]

end
end XorOpenProblems.Ladder
