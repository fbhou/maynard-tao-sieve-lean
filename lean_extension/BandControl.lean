module

public import Slabs

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Turning slice orthogonality near the faces into a coercive bound after
finitely many conditions. All constants may depend on the dimension. -/

variable {n : ℕ} {a g : ℝ}

lemma balance (i : Fin (n+1)) (r : L2Simplex (n+1)) (a : ℝ) :
    let b := band i a r
    let z := r-b
    form n r r = form n z z + omitForm (Mk_val n) i b b -
                 2*⟪b,A_op i r⟫+⟪b,A_op i b⟫ := by
  intro b z
  have hb : band i a b = b := band_idem i a r
  have hz : band i a z = 0 := band_exterior i a r
  have ho : ⟪b,z⟫=0 := orthogonal_pair hb hz
  have hm : ⟪b,T_del (units _) i z⟫=0 := by
    apply orthogonal_pair hb
    rw [← core_comm,hz,map_zero]
  have hi : form n b z = -⟪b,A_op i z⟫ := by
    rw [form,ho,unit_split i,inner_add_right,hm]
    ring
  have he : form n b b = omitForm (Mk_val n) i b b - ⟪b,A_op i b⟫ := by
    unfold form omitForm
    ring
  have hx : r = b+z := (add_sub_cancel b r).symm
  have ht : form n r r = form n b b + 2*form n b z + form n z z := by
    conv_lhs => rw [hx]
    rw [form_add,form_symm b,form_symm z,form_add,form_add,form_symm z b]
    ring
  have hc : ⟪b,A_op i r⟫ = ⟪b,A_op i b⟫+⟪b,A_op i z⟫ := by
    conv_lhs => rw [hx,map_add,inner_add_right]
  linarith only [ht,hi,he,hc]

lemma slab_bound (k : ℕ) (i : Fin (n+2)) (r : L2Simplex (n+2))
    (ha : 0 < a) (hg : 0 < g) (hs : (n+2:ℝ) ≤ (2^k:ℕ)*a)
    (hc : smallAt n k (r-band i a r))
    (hb : g*‖band i a r‖^2 ≤ omitForm (Mk_val (n+1)) i (band i a r) (band i a r)) :
    (g/2)*‖band i a r‖^2 ≤ form (n+1) r r + (Mk_val (n+1)+2/g)*a*‖r‖^2 := by
  let b := band i a r
  have h0 : 0 ≤ ⟪b,A_op i b⟫ := by
    rw [inner_A_op_self];exact integral_nonneg fun _ => sq_nonneg _
  have ch : ⟪b,A_op i r⟫ ≤ ‖b‖*(√a*‖r‖) := by
    have hbb : ⟪b,A_op i r⟫ = ⟪b,band i a (A_op i r)⟫ := by
      rw [← band_symm]
      exact congrArg (fun z => ⟪z,A_op i r⟫) (band_idem i a r).symm
    rw [hbb]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
       (mul_le_mul_of_nonneg_left (band_line i r ha.le) (norm_nonneg _)))
  have hprod : 2*⟪b,A_op i r⟫ ≤ g/2*‖b‖^2 + 2/g*a*‖r‖^2 := by
    apply le_of_mul_le_mul_left _ hg
    have hq := sq_nonneg (g*‖b‖-2*√a*‖r‖)
    have hq' := congrArg (fun x => x*‖r‖^2) (Real.sq_sqrt ha.le)
    have hz : g*(2/g)=2 := mul_div_cancel₀ _ hg.ne'
    linarith only [hq,hq',congrArg (fun x => x*a*‖r‖^2) hz,
       mul_le_mul_of_nonneg_left ch hg.le]
  have hmass := essential_bound k hc ha.le hs
  have hm := Mk_val_nonneg (n+1)
  have hh : -Mk_val (n+1)*a*‖r‖^2 ≤ form (n+1) (r-b) (r-b) := by
    refine le_trans ?_ hmass
    exact mul_le_mul_of_nonpos_left (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
       (exterior_norm i a r)) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ha.le)
  have hbal := balance i r a
  dsimp only at hbal
  unfold b at *
  linarith only [h0,hprod,hh,hbal,hb]

def cost (n : ℕ) : ℝ := Mk_val (n+1)/(64*(n+2:ℝ))
def localCost (n : ℕ) (g : ℝ) := Mk_val (n+1)+2/g

lemma cost_pos (n : ℕ) : 0 < cost n := by
  have h := (Mk_val_nonneg n).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self n))
  exact div_pos h (by positivity)

lemma decay_scale (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hscale : (2^k:ℕ)*a = 16*(n+2:ℝ)) :
    (1-a/2)^(2^k:ℕ) ≤ 1/(8*(n+2:ℝ)) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have ht : 0 ≤ 1-a/2 := by linarith
  have hB := one_add_mul_le_pow (by linarith : -2 ≤ a/2) (2^k:ℕ)
  calc
    _ ≤ (1-a/2)^(2^k:ℕ) * (1+a/2)^(2^k:ℕ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hscale,hB]) (by positivity)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg ht (by positivity)) (by nlinarith [sq_nonneg a])

lemma power_separation (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1)
    (hscale : (2^k:ℕ)*a = 16*(n+2:ℝ))
    (r : L2Simplex (n+2)) (hc : smallAt n k r)
    (hs : ∀ i, ‖band i a r‖ ≤ 1/(8*(n+2:ℝ))*‖r‖) :
    cost n * a * ‖r‖^2 ≤ form (n+1) r r := by
  have hm := Mk_val_nonneg (n+1)
  have hnorm : ‖R_op (units (n+2)) (2^k) r‖ ≤ 1/4*Mk_val (n+1)^(2^k:ℕ)*‖r‖ := by
    refine (R_le_deletions r).trans ?_
    refine le_trans (b:=∑ _i : Fin (n+2), Mk_val (n+1)^(2^k:ℕ) *
      (1/(8*(n+2:ℝ))*‖r‖ + 1/(8*(n+2:ℝ))*‖r‖)) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      refine (split_power i (absL2 r) (by positivity : 0 < (2^k:ℕ)) ha').trans ?_
      rw [band_abs,absL2_norm]
      exact mul_le_mul_of_nonneg_left (add_le_add (hs i)
        (mul_le_mul_of_nonneg_right (decay_scale k ha.le ha' hscale) (norm_nonneg _))) (by positivity)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      apply le_of_eq
      field_simp
      ring
  let u := a/(64*(n+2:ℝ))
  have hu : u ≤ 1 := by unfold u;rw [div_le_iff₀ (by positivity)];linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have he : (1:ℝ)/4+1/4 ≤ (1-u)^(2^k:ℕ) := by
    have h1 : (2^k:ℕ)*u = (1:ℝ)/4 := by
      unfold u
      rw [← mul_div_assoc, hscale]
      field_simp
      ring
    rw [sub_eq_add_neg]
    exact le_trans (by linarith only [h1]) (one_add_mul_le_pow (by linarith : -2 ≤ -u) (2^k:ℕ))
  have hf := finite_power k hc (t:=(1-u)*Mk_val (n+1)) (mul_nonneg (sub_nonneg.mpr hu) hm)
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right he (by positivity)) hnorm
  rw [form,real_inner_self_eq_norm_sq,real_inner_comm (A_u _ r) r]
  unfold u at hf
  unfold cost
  change _ ≤ Mk_val (n+1)*‖r‖^2 - ⟪A_u (units (n+2)) r,r⟫
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [hf]


def spread (n : ℕ) (g : ℝ) := 2/g * (1 + localCost n g / cost n)

lemma localCost_pos (n : ℕ) (hg : 0 < g) : 0 < localCost n g :=
  add_pos_of_nonneg_of_pos (Mk_val_nonneg _) (by positivity)

lemma spread_pos (n : ℕ) (hg : 0 < g) : 0 < spread n g := by
  have h := cost_pos n
  have h' := localCost_pos n hg
  unfold spread
  positivity

lemma threshold_control (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) (hg : 0 < g)
    (hscale : (2^k:ℕ)*a = 16*(n+2:ℝ))
    (hsmall : (cost n+localCost n g)*a ≤ g/2*(1/(8*(n+2:ℝ)))^2)
    (r : L2Simplex (n+2)) (hc : smallAt n k r)
    (hx : ∀ i, smallAt n k (r-band i a r))
    (hb : ∀ i, g*‖band i a r‖^2 ≤ omitForm (Mk_val (n+1)) i (band i a r) (band i a r)) :
    cost n * a * ‖r‖^2 ≤ form (n+1) r r ∧
    ∀ i, ‖band i a r‖^2 ≤ spread n g * form (n+1) r r := by
  have hi : (n+2:ℝ) ≤ (2^k:ℕ)*a := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have h (i) : g/2*‖band i a r‖^2 ≤ form (n+1) r r + localCost n g*a*‖r‖^2 :=
    slab_bound k i r ha hg hi (hx i) (hb i)
  have hc' : cost n * a * ‖r‖^2 ≤ form (n+1) r r := by
    by_contra! hneg
    refine hneg.not_ge (power_separation k ha ha' hscale r hc ?_)
    intro i
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < g/2)
    linarith only [h i,hneg,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖r‖)]
  refine ⟨hc',fun i => ?_⟩
  have hu := cost_pos n
  have hv := mul_le_mul_of_nonneg_left hc' (localCost_pos n hg).le
  apply le_of_mul_le_mul_left _ (show 0 < g/2*cost n by positivity)
  have he : g/2*cost n*(spread n g*form (n+1) r r) =
      (cost n+localCost n g)*form (n+1) r r := by
    unfold spread
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (h i) hu.le,hv]

lemma choose_scale (n : ℕ) {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    ∃ (k : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ a ≤ b ∧
       (2^k:ℕ)*a = 16*(n+2:ℝ) ∧
       (cost n+localCost n g)*a ≤ g/2*(1/(8*(n+2:ℝ)))^2 := by
  let A := fun k : ℕ => (16*(n+2:ℝ))/((2^k:ℕ):ℝ)
  have hlim : Filter.Tendsto A atTop (𝓝 0) := by
    unfold A
    push_cast
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl := hlim.const_mul (cost n+localCost n g)
  rw [mul_zero] at hl
  obtain ⟨k,hk,hb',hq⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    ((hlim.eventually (gt_mem_nhds hb)).and
      (hl.eventually (gt_mem_nhds (by positivity : 0 < g/2*(1/(8*(n+2:ℝ)))^2))))).exists
  exact ⟨k,A k,by unfold A;positivity,hk.le,hb'.le,by unfold A;field_simp,hq.le⟩

end
end XorOpenProblems.Count

