module

public import Channel

@[expose] public section

namespace XorOpenProblems.Charge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Gap
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Moving the thin test among the labeled positions. The non-diagonal
entries in the limit are given by the exact pairing on a face. -/

open Finset
variable {n : ℕ}

def rotate (σ : Equiv.Perm (Fin n)) : C(↥(simplex n), ↥(simplex n)) where
  toFun x := ⟨x.1 ∘ σ, (simplex_perm_mem σ x.1).mpr x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    exact fun j => (continuous_apply (σ j)).comp continuous_subtype_val

def rot (σ : Equiv.Perm (Fin n)) (h : CSimplex n) := h.compContinuous (rotate σ)

theorem rot_toL2 (σ : Equiv.Perm (Fin n)) (h : CSimplex n) :
    toL2 (rot σ h) = permL2 σ (toL2 h) := by
  apply Lp.ext
  filter_upwards [toL2_ae_eq (rot σ h), permL2_ae_eq σ (toL2 h),
    (permL2_measurePreserving σ).quasiMeasurePreserving.ae (toL2_ae_eq h),
    ae_restrict_mem (simplex_measurableSet n)] with x hx hy hz hm
  rw [hx,hy,hz,extSimplex_of_mem _ hm,extSimplex_of_mem _ ((simplex_perm_mem σ x).mpr hm)]
  rfl

def sw (i : Fin (n+1)) := Equiv.swap (Fin.last n) i

def total (h : CSimplex (n+1)) : CSimplex (n+1) := ∑ i, rot (sw i) h

lemma total_toL2 (h : CSimplex (n+1)) :
    toL2 (total h) = ∑ i, permL2 (sw i) (toL2 h) := by
  simp only [total,map_sum,rot_toL2]

lemma sw_pair (i : Fin (n+1)) (f g : L2Simplex (n+1)) :
    ⟪permL2 (sw i) f,g⟫ = ⟪f,permL2 (sw i) g⟫ := by
  rw [← permL2_inner (sw i) f,permL2_mul]
  simp only [sw,Equiv.swap_mul_self,permL2_one]

lemma sw_form (i : Fin (n+1)) (f g : L2Simplex (n+1)) :
    form n (permL2 (sw i) f) g = form n f (permL2 (sw i) g) := by
  have he : A_u (units _) (permL2 (sw i) g) = permL2 (sw i) (A_u (units _) g) :=
    A_u_permL2 _ _ _
  rw [form,form,sw_pair,sw_pair,he]

lemma total_pair (h f : CSimplex (n+1)) :
    ⟪toL2 (total h),toL2 f⟫ = ⟪toL2 h,toL2 (total f)⟫ := by
  rw [total_toL2,total_toL2,sum_inner,inner_sum]
  exact sum_congr rfl (fun _ _ => sw_pair _ _ _)

lemma total_form (h f : CSimplex (n+1)) :
    form n (toL2 (total h)) (toL2 f) = form n (toL2 h) (toL2 (total f)) := by
  have he (i : Fin (n+1)) : A_u (units _) (permL2 (sw i) (toL2 f)) =
      permL2 (sw i) (A_u (units _) (toL2 f)) := A_u_permL2 _ _ _
  rw [form,form,total_pair,total_toL2,total_toL2,map_sum,sum_inner,inner_sum]
  simp_rw [he,sw_pair,inner_sum]

lemma column_swap (v : CSimplex n) (hs : ∀ σ,permL2 σ (toL2 v) = toL2 v)
    (i j : Fin n) :
    permL2 (Equiv.swap i.castSucc j.castSucc) (toL2 (column v)) = toL2 (column v) := by
  have hv : rot (Equiv.swap i j) v = v := toL2_injective (by rw [rot_toL2,hs])
  rw [← rot_toL2]
  congr 1
  ext x
  have he : down n (rotate (Equiv.swap i.castSucc j.castSucc) x) =
      rotate (Equiv.swap i j) (down n x) := by
    apply Subtype.ext
    ext l
    change x.1 (Equiv.swap i.castSucc j.castSucc l.castSucc) =
      x.1 ((Equiv.swap i j l).castSucc)
    by_cases hl : l = i
    · subst l; simp
    by_cases hj : l = j
    · subst l; simp
    rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hl) (by simpa using hj),
        Equiv.swap_apply_of_ne_of_ne hl hj]
  change v (down n (rotate _ x)) = v (down n x)
  rw [he]
  exact DFunLike.congr_fun hv (down n x)

lemma double_swap (v : CSimplex n) (hs : ∀ σ,permL2 σ (toL2 v) = toL2 v)
    (i j : Fin (n+1)) :
    permL2 (sw i) (permL2 (sw j) (toL2 (column v))) =
      permL2 (sw (sw i j)) (toL2 (column v)) := by
  have hrefl (f : L2Simplex (n+1)) : permL2 (Equiv.refl (Fin (n+1))) f = f :=
    permL2_one f
  rcases eq_or_ne i (Fin.last n) with rfl|hi
  · simp [sw,hrefl]
  rcases eq_or_ne j (Fin.last n) with rfl|hj
  · simp [sw,hrefl]
  rcases eq_or_ne i j with rfl|hij
  · rw [permL2_mul]
    simp [sw,permL2_one,hrefl]
  have h0 : sw i j = j := Equiv.swap_apply_of_ne_of_ne hj hij.symm
  have he : sw i * sw j = sw j * Equiv.swap j i := by
    have hz := Equiv.swap_mul_swap_mul_swap hi hij
    rw [Equiv.swap_comm i (Fin.last n)] at hz
    rw [← hz]
    unfold sw
    rw [← mul_assoc,← mul_assoc,Equiv.swap_mul_self,one_mul]
  have hfix : permL2 (Equiv.swap j i) (toL2 (column v)) = toL2 (column v) := by
    obtain ⟨a,rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    obtain ⟨b,rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    exact column_swap v hs b a
  rw [permL2_mul,he,← permL2_mul,hfix,h0]

lemma total_column_fixed (v : CSimplex n) (hs : ∀ σ,permL2 σ (toL2 v) = toL2 v)
    (i : Fin (n+1)) :
    permL2 (sw i) (toL2 (total (column v))) = toL2 (total (column v)) := by
  rw [total_toL2,permL2_sum]
  exact Fintype.sum_equiv (sw i) _ _ (double_swap v hs i)

lemma total_fixed (f : CSimplex (n+1))
    (hs : ∀ i : Fin (n+1),permL2 (sw i) (toL2 f) = toL2 f) :
    toL2 (total f) = ((n+1:ℕ):ℝ) • toL2 f := by
  rw [total_toL2]
  simp only [hs,sum_const,card_univ,Fintype.card_fin]
  norm_cast

lemma rotated_column_face (v : CSimplex n) (i : Fin n) :
    section0 (rot (sw i.castSucc) (column v)) = v.compContinuous (atZero i) := by
  ext y
  change v (down n (rotate (sw i.castSucc) (embedZero n y))) = v (atZero i y)
  apply congrArg v
  apply Subtype.ext
  ext j
  change (embedZero n y).1 (sw i.castSucc j.castSucc) = Function.update y.1 i 0 j
  by_cases h : j = i
  · subst j
    rw [sw,Equiv.swap_apply_right,Function.update_self]
    exact Fin.insertNth_apply_same (α:=fun _ => ℝ) (Fin.last n) 0 y.1
  rw [sw,Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _) (by simpa using h),
      Function.update_of_ne h]
  exact congrArg (fun z : simplex n => z.1 j) (down_embed y)

lemma total_face (v : CSimplex n) :
    section0 (total (column v)) = (∑ i, v.compContinuous (atZero i)) + v := by
  ext y
  change (∑ i, rot (sw i) (column v)) (embedZero n y) = _
  rw [Fin.sum_univ_castSucc]
  simp only [add_apply,FunLike.coe_sum,Finset.sum_apply]
  congr 1
  · exact sum_congr rfl (fun i _ => DFunLike.congr_fun (rotated_column_face v i) y)
  · change v (down n (rotate (sw (Fin.last n)) (embedZero n y))) = v y
    have h : rotate (sw (Fin.last n)) (embedZero n y) = embedZero n y := by
      apply Subtype.ext
      ext i
      change (embedZero n y).1 (sw _ i) = _
      simp [sw]
    rw [h,down_embed]

def coeff (n : ℕ) := 1 + (n:ℝ)*Mk_val n

theorem charge_corner (v : CSimplex (n+1)) (hv : ‖toL2 v‖=1)
    (he : A_u (units (n+1)) (toL2 v) = Mk_val (n+1) • toL2 v) :
    ⟪toL2 v,toL2 (section0 (total (column v)))⟫ = coeff (n+1) := by
  rw [total_face,map_add,map_sum,inner_add_right,inner_sum,real_inner_self_eq_norm_sq,hv]
  have h (i : Fin (n+1)) : ⟪toL2 v,toL2 (v.compContinuous (atZero i))⟫ = Mk_val (n+1) := by
    rw [real_inner_comm,trace_pair i v he,hv]
    ring
  simp only [h, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,coeff]
  ring

end
end XorOpenProblems.Charge

