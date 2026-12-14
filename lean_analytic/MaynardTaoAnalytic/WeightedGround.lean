module

public import MaynardTaoAnalytic.RowPair

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A single bounded coordinatewise decreasing representative of
the normalized weighted maximizer, with the eigen-equation at every
point of the closed simplex. -/
open Set Finset
variable {n : ℕ}

structure Model (u : Fin n → ℝ) (T : ℝ) (F : Vec n → ℝ) : Prop extends Fit 1 F where
  pos : ∀ x,0 ≤ F x
  dec : ∀ x y,(∀ i,0 ≤ x i) → (∀ i,x i ≤ y i) → F y ≤ F x
  unit : mass F = 1
  eig : ∀ x ∈ simplex n, (∑ i,u i * line i F x) = T * F x

lemma ext_meas (gC : CSimplex n) : Measurable (extSimplex gC) := by
  refine measurable_of_isClosed fun s hs => ?_
  have hpre : extSimplex gC ⁻¹' s =
      (Subtype.val '' (gC ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then (simplex n)ᶜ else ∅) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
    by_cases hx : x ∈ simplex n
    · rw [extSimplex_of_mem gC hx]
      constructor
      · intro h; left; exact ⟨⟨x, hx⟩, h, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | h2)
        · exact hy
        · split_ifs at h2 with h0
          · exact absurd hx h2
          · exact h2.elim
    · rw [extSimplex_of_notMem gC hx]
      constructor
      · intro h; right; simp [h, hx]
      · rintro (⟨y, _, rfl⟩ | h2)
        · exact absurd y.2 hx
        · split_ifs at h2 with h0
          · exact h0
          · exact h2.elim
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact ((hs.preimage gC.continuous).isCompact.image continuous_subtype_val).isClosed.measurableSet
  · split_ifs
    · exact (simplex_measurableSet n).compl
    · exact MeasurableSet.empty

lemma ext_fit (g : CSimplex n) : Fit 1 (extSimplex g) := by
  refine ⟨⟨ext_meas g,‖g‖,norm_nonneg _,extSimplex_abs_le g⟩,fun x h => ?_⟩
  by_contra hx
  exact h (extSimplex_of_notMem g hx)

lemma ext_lift (g : CSimplex n) : (ext_fit g).trial.lift = toL2 g :=
  Lp.ext ((ext_fit g).trial.ae.trans (toL2_ae_eq g).symm)

lemma weighted_model {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) :
    ∃ F, Model u (M_var u) F ∧ ∀ i,energy i F = J_func i (Fhat hu) := by
  obtain ⟨g,hg,hq,hl,hne,he⟩ := maximizer_continuous_pos_lipschitz _ u hu
  obtain ⟨w,_,_,_,hgrad,_,hw⟩ := maximizer_C1_and_strict_decrease hu hg hq hl
  let c := ‖toL2 g‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hne)
  let F := fun x => c * extSimplex g x
  have hf : Fit 1 F := (ext_fit g).scale c
  have hp (x) : 0 ≤ F x := by
    refine mul_nonneg hc.le ?_
    by_cases h : x ∈ simplex (n+2)
    · rw [extSimplex_of_mem g h];exact (hg _).le
    · rw [extSimplex_of_notMem g h]
  have hmass : mass F = 1 := by
    unfold F;rw [mass_scale]
    have h : mass (extSimplex g) = ‖toL2 g‖^2 := by
      rw [mass,← (ext_fit g).trial.norm,ext_lift]
    rw [h];unfold c;field_simp [norm_ne_zero_iff.mpr hne]
  refine ⟨F,⟨hf,hp,?_,hmass,?_⟩,?_⟩
  · intro x y hx hxy
    by_cases hy : y ∈ simplex (n+2)
    · have hxs : x ∈ simplex (n+2) := ⟨hx,(sum_le_sum (fun i _ => hxy i)).trans hy.2⟩
      unfold F
      rw [extSimplex_of_mem g hy,extSimplex_of_mem g hxs]
      apply mul_le_mul_of_nonneg_left _ hc.le
      have hd := hgrad ⟨x,hxs⟩ ⟨y,hy⟩
      have hneg : ∫ t in (0:ℝ)..1, ∑ i,(y i-x i)*extSimplex (w i) (segPt x y t) ≤ 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine integral_nonpos_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hm := segPt_mem_simplex hxs hy ht.1.le ht.2
        exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hxy i))
          (by rw [extSimplex_of_mem _ hm];exact ((hw i ⟨segPt x y t,hm⟩).1.trans_lt (hw i ⟨segPt x y t,hm⟩).2).le)
      linarith
    · have hz : F y = 0 := by unfold F;rw [extSimplex_of_notMem _ hy,mul_zero]
      rw [hz];exact hp _
  · intro x hx
    have h := congrArg (fun f : CSimplex (n+2) => f ⟨x,hx⟩) hq
    simp only [A_u_C,sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
      A_C_op_apply] at h
    have hz (i) : line i F x = c * A_raw i (extSimplex g) x := by
      rw [← (ext_fit g).trial.raw]
      simp only [F,line,integral_const_mul]
    simp only [hz,mul_left_comm (u _) c,← mul_sum,h,F,extSimplex_of_mem _ hx]
    ring
  · intro i
    have h₀ := Fhat_spec hu
    have hne' : Fhat hu ≠ 0 := norm_ne_zero_iff.mp (by rw [h₀.1];norm_num)
    obtain ⟨r,hr⟩ := maximizer_unique hu hne' he h₀.2.2
    have heq : hf.trial.lift = (c*r) • Fhat hu := by
      rw [mul_smul,← hr]
      apply Lp.ext
      filter_upwards [hf.trial.ae,Lp.coeFn_smul c (toL2 g),toL2_ae_eq g] with x h₁ h₂ h₃
      simp only [h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃,F]
    have hs : (c*r)^2 = 1 := by
      have ht : ‖hf.trial.lift‖^2 = 1 := hf.trial.norm.trans hmass
      rwa [heq,norm_smul,Real.norm_eq_abs,h₀.1,mul_one,sq_abs] at ht
    rw [hf.trial.energy_eq,heq,map_smul,real_inner_smul_left,inner_smul_right,
      inner_A_op_self,← mul_assoc,← sq,hs,one_mul]

end
end MaynardTaoAnalytic.Relative

