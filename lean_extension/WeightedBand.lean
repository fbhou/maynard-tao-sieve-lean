module

public import WeightedPower

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! On the complement of finitely many compact tests, small projections
onto every narrow band force separation from the threshold. -/

variable {n : ℕ} {a g : ℝ} {u : Fin (n+2) → ℝ}

lemma balance (u : Fin (n+2) → ℝ) (i : Fin (n+2)) (r : L2Simplex (n+2)) (a : ℝ) :
    let b := band i a r
    let z := r-b
    form u (B_const u) r r = form u (B_const u) z z +
        (B_const u*‖b‖^2-⟪b,T_del u i b⟫) -
                 2*(u i*⟪b,A_op i r⟫)+u i*⟪b,A_op i b⟫ := by
  intro b z
  have hb : band i a b = b := band_idem i a r
  have hz : band i a z = 0 := band_exterior i a r
  have ho : ⟪b,z⟫=0 := orthogonal_pair hb hz
  have hm : ⟪b,T_del u i z⟫=0 := by
    apply orthogonal_pair hb
    rw [← core_comm,hz,map_zero]
  have hi : form u (B_const u) b z = -(u i*⟪b,A_op i z⟫) := by
    rw [form,ho,weighted_split u i,inner_add_right,hm,real_inner_smul_right]
    ring
  have he : form u (B_const u) b b = B_const u*‖b‖^2-⟪b,T_del u i b⟫-u i*⟪b,A_op i b⟫ := by
    rw [form,real_inner_self_eq_norm_sq,weighted_split u i,inner_add_right,real_inner_smul_right]
    ring
  have hx : r = b+z := (add_sub_cancel b r).symm
  have ht : form u (B_const u) r r = form u (B_const u) b b +
      2*form u (B_const u) b z + form u (B_const u) z z := by
    conv_lhs => rw [hx]
    rw [form_add,form_symm b,form_symm z,form_add,form_add,form_symm z b]
    ring
  have hc : ⟪b,A_op i r⟫ = ⟪b,A_op i b⟫+⟪b,A_op i z⟫ := by
    conv_lhs => rw [hx,map_add,inner_add_right]
  linarith only [ht,hi,he,congrArg (fun x => u i*x) hc]

def localCost (u : Fin (n+2) → ℝ) (g : ℝ) := B_const u+2/g*(∑ j,u j)^2

lemma slab_bound (hu : ∀ i,0 < u i) (k : ℕ) (i : Fin (n+2)) (r : L2Simplex (n+2))
    (ha : 0 < a) (hg : 0 < g) (hs : (n+2:ℝ) ≤ (2^k:ℕ)*a)
    (hc : smallAt u k (r-band i a r))
    (hb : g*‖band i a r‖^2 ≤ B_const u*‖band i a r‖^2-⟪band i a r,T_del u i (band i a r)⟫) :
    (g/2)*‖band i a r‖^2 ≤ form u (B_const u) r r + localCost u g*a*‖r‖^2 := by
  let b := band i a r
  have h0 : 0 ≤ u i*⟪b,A_op i b⟫ := by
    rw [inner_A_op_self];exact mul_nonneg (hu i).le (integral_nonneg fun _ => sq_nonneg _)
  have ch : u i*⟪b,A_op i r⟫ ≤ (∑ j,u j)*(‖b‖*(√a*‖r‖)) := by
    have hbb : ⟪b,A_op i r⟫ = ⟪b,band i a (A_op i r)⟫ := by
      rw [← band_symm]
      exact congrArg (fun z => ⟪z,A_op i r⟫) (band_idem i a r).symm
    rw [hbb]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
       (mul_le_mul_of_nonneg_left (band_line i r ha.le) (norm_nonneg _)))) (hu i).le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f:=u) (fun j _ => (hu j).le) (Finset.mem_univ i)) (by positivity)
  have hprod : 2*(u i*⟪b,A_op i r⟫) ≤ g/2*‖b‖^2 + 2/g*(∑ j,u j)^2*a*‖r‖^2 := by
    apply le_of_mul_le_mul_left _ hg
    have hq := sq_nonneg (g*‖b‖-2*(∑ j,u j)*√a*‖r‖)
    have hq' := congrArg (fun x => (∑ j,u j)^2*x*‖r‖^2) (Real.sq_sqrt ha.le)
    have hz : g*(2/g)=2 := mul_div_cancel₀ _ hg.ne'
    linarith only [hq,hq',congrArg (fun x => x*(∑ j,u j)^2*a*‖r‖^2) hz,
       mul_le_mul_of_nonneg_left ch hg.le]
  have hmass := essential_bound hu k hc ha.le hs
  have hm := B_const_nonneg u
  have hh : -B_const u*a*‖r‖^2 ≤ form u (B_const u) (r-b) (r-b) := by
    refine le_trans ?_ hmass
    exact mul_le_mul_of_nonpos_left (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
       (exterior_norm i a r)) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ha.le)
  have hbal := balance u i r a
  dsimp only at hbal
  unfold b at *
  unfold localCost
  linarith only [h0,hprod,hh,hbal,hb]

def spread (u : Fin (n+2) → ℝ) (g : ℝ) := 2/g * (1 + localCost u g / cost u)

lemma localCost_pos (hm : 0 < B_const u) (hg : 0 < g) : 0 < localCost u g :=
  add_pos_of_pos_of_nonneg hm (by positivity)

lemma spread_pos (hm : 0 < B_const u) (hg : 0 < g) : 0 < spread u g := by
  have h := cost_pos hm
  have h' := localCost_pos hm hg
  unfold spread
  positivity

lemma threshold_control (hu : ∀ i,0 < u i) (hm : 0 < B_const u) (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) (hg : 0 < g)
    (hscale : (2^k:ℕ)*a = 16*(n+2:ℝ))
    (hsmall : (cost u+localCost u g)*a ≤ g/2*(1/(8*(n+2:ℝ)))^2)
    (r : L2Simplex (n+2)) (hc : smallAt u k r)
    (hx : ∀ i, smallAt u k (r-band i a r))
    (hb : ∀ i, g*‖band i a r‖^2 ≤ 
       B_const u*‖band i a r‖^2-⟪band i a r,T_del u i (band i a r)⟫) :
    cost u * a * ‖r‖^2 ≤ form u (B_const u) r r ∧
    ∀ i, ‖band i a r‖^2 ≤ spread u g * form u (B_const u) r r := by
  have hi : (n+2:ℝ) ≤ (2^k:ℕ)*a := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have h (i) : g/2*‖band i a r‖^2 ≤ form u (B_const u) r r + localCost u g*a*‖r‖^2 :=
    slab_bound hu k i r ha hg hi (hx i) (hb i)
  have hc' : cost u * a * ‖r‖^2 ≤ form u (B_const u) r r := by
    by_contra! hneg
    refine hneg.not_ge (power_separation hu k ha ha' hscale r hc ?_)
    intro i
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < g/2)
    linarith only [h i,hneg,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖r‖)]
  refine ⟨hc',fun i => ?_⟩
  have hcost := cost_pos hm
  have hv := mul_le_mul_of_nonneg_left hc' (localCost_pos hm hg).le
  apply le_of_mul_le_mul_left _ (show 0 < g/2*cost u by positivity)
  have he : g/2*cost u*(spread u g*form u (B_const u) r r) =
      (cost u+localCost u g)*form u (B_const u) r r := by
    unfold spread
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (h i) hcost.le,hv]

lemma choose_scale (u : Fin (n+2) → ℝ) {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    ∃ (k : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ a ≤ b ∧
       (2^k:ℕ)*a = 16*(n+2:ℝ) ∧
       (cost u+localCost u g)*a ≤ g/2*(1/(8*(n+2:ℝ)))^2 := by
  let A := fun k : ℕ => (16*(n+2:ℝ))/((2^k:ℕ):ℝ)
  have hlim : Filter.Tendsto A atTop (𝓝 0) := by
    unfold A
    push_cast
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl := hlim.const_mul (cost u+localCost u g)
  rw [mul_zero] at hl
  obtain ⟨k,hk,hb',hq⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    ((hlim.eventually (gt_mem_nhds hb)).and
      (hl.eventually (gt_mem_nhds (by positivity : 0 < g/2*(1/(8*(n+2:ℝ)))^2))))).exists
  exact ⟨k,A k,by unfold A;positivity,hk.le,hb'.le,by unfold A;field_simp,hq.le⟩

end
end XorOpenProblems.Weighted
