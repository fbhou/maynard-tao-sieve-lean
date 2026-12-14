module

public import MaynardTaoAnalytic.PackingTiers
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! An affine upper bound for the reciprocal of Shearer's function, and
its propagation through the Ramsey recursion for tiers 2, 3 and 4. -/
namespace MaynardTaoAnalytic.Tail
open Real Finset MeasureTheory Set
open scoped Classical

noncomputable def C2 (s : ℝ) := 0.255*s + 3.895
noncomputable def C3 (s : ℝ) := 0.085*(s+1)*(s+2) + 1.82*(s+1) + 1
noncomputable def C4 (s : ℝ) := 0.02125*(s+1)*(s+2)*(s+3) + 3.64/6*(s+1)*(s+2) + (s+3)/2
noncomputable def C5 (s : ℝ) := (s+1)*(s+2)*(s+3)*(s+4)*(s+5)/120

lemma shearer_linear {t : ℝ} (ht : 0 ≤ t) : 1 ≤ C2 t * shearerF t := by
  let c := C2 t
  have hc : 0 < c := by unfold c C2; linarith
  have hquad : 24*c*shearerF 32 ≤ c^2 * shearerF t +
      144 * (shearerF 32 + (t - 32) * shearerNegDeriv 32) := by
    unfold shearerF shearerNegDeriv
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (shearerF_integrableOn (by norm_num : (0:ℝ) ≤ 32))
        ((shearerNegDeriv_integrableOn (by norm_num : (0:ℝ)<32)).const_mul (t-32)),
      ← integral_const_mul]
    have hi := (shearerF_integrableOn (by norm_num : (0:ℝ) ≤ 32)).add
      ((shearerNegDeriv_integrableOn (by norm_num : (0:ℝ)<32)).const_mul (t-32))
    simp only [Pi.add_def] at hi
    rw [← integral_add ((shearerF_integrableOn ht).const_mul (c^2)) (hi.const_mul 144)]
    refine integral_mono_ae ((shearerF_integrableOn (by norm_num : (0:ℝ) ≤ 32)).const_mul _)
      (((shearerF_integrableOn ht).const_mul _).add (hi.const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hp : 0 < 1 + (t-1)*x := by nlinarith [hx.1, hx.2]
    have hq : 0 < 1 + ((32:ℝ)-1)*x := by linarith [hx.1]
    generalize hd : (1+((32:ℝ)-1)*x) = d at hq ⊢
    generalize he : (1+(t-1)*x) = e at hp ⊢
    have hr : (t-32)*x = e-d := by linarith
    have hmul : (t-32)*(x*(1-x)) = (e-d)*(1-x) := by rw [← mul_assoc, hr]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2.le)
      (sq_nonneg (c*d-12*e)), congrArg (fun w => w * e) hmul]
  have hf : 0.0831462 ≤ shearerF 32 ∧ shearerF 32 ≤ 0.0831463 := by
    rw [shearerF_closed_form (by norm_num) (by norm_num), show (32:ℝ)=2^5 by norm_num, log_pow]
    push_cast
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hid := shearer_diff_identity (by norm_num : (0:ℝ) < 32)
  have ha : 144 * shearerNegDeriv 32 ≤ 0.255 * (24*shearerF 32-1) := by linarith [hf.2]
  have hb : 144 * (shearerF 32 - 32*shearerNegDeriv 32) ≤ 3.895*(24*shearerF 32-1) := by
    linarith [hf.1]
  have hle : 144 * (shearerF 32 + (t-32)*shearerNegDeriv 32) ≤ c*(24*shearerF 32-1) := by
    unfold c C2; linarith [mul_le_mul_of_nonneg_right ha ht]
  apply le_of_mul_le_mul_left _ hc
  change c*1 ≤ c*(c*shearerF t)
  linarith

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

lemma tier_two (V : Finset α) {t : ℕ} (ht : CliqueBoundOn G V t) (hi : IndepBoundOn G V 2) :
    (V.card:ℝ) ≤ t * C2 t := by
  -- The complement graph `Gᶜ` is triangle-free on `V` (`CliqueBoundOn Gᶜ V 2`) and has max degree `≤ t`
  have htf_compl : CliqueBoundOn Gᶜ V 2 := by
    intro K hK hcl
    refine hi K hK fun x hx y hy hadj => ?_
    by_cases hxy : x = y
    · exact G.loopless.irrefl x (hxy ▸ hadj)
    · exact (hcl x hx y hy hxy).2 hadj
  have hdeg_le : ∀ v ∈ V, (V.filter (fun u => Gᶜ.Adj v u)).card ≤ t := fun v hv => by
    have hcl_N : FinsetIsClique G.Adj (V.filter (fun u => Gᶜ.Adj v u)) := by
      intro x hx y hy hxy
      by_contra hnot
      have hxV := (Finset.mem_filter.mp hx).1
      have hyV := (Finset.mem_filter.mp hy).1
      have hvx := (Finset.mem_filter.mp hx).2
      have hvy := (Finset.mem_filter.mp hy).2
      have hind3 : FinsetIsIndep G.Adj ({v, x, y} : Finset α) := by
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact hvx.2
        · exact hvy.2
        · intro h; exact hvx.2 (G.symm.symm _ _ h)
        · exact G.loopless.irrefl _
        · exact hnot
        · intro h; exact hvy.2 (G.symm.symm _ _ h)
        · intro h; exact hnot (G.symm.symm _ _ h)
        · exact G.loopless.irrefl _
      have hcard3 : ({v, x, y} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvx.1, hvy.1]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
      have hsub3 : ({v, x, y} : Finset α) ⊆ V := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      have hle2 := hi {v, x, y} hsub3 hind3
      omega
    exact ht _ (Finset.filter_subset _ V) hcl_N
  obtain ⟨I, hIV, hI_ind_compl, hI_bound⟩ := shearer_triangle_free_indep Gᶜ V htf_compl
  -- `I` is independent in `Gᶜ`, hence a clique in `G`, so `I.card ≤ t`!
  have hI_le_t : (I.card : ℝ) ≤ (t : ℝ) := by
    have hcl_I : FinsetIsClique G.Adj I := by
      intro x hx y hy hxy
      by_contra hnot
      exact hI_ind_compl x hx y hy ⟨hxy, hnot⟩
    exact_mod_cast ht I hIV hcl_I
  have hsum_ge : (V.card : ℝ) * shearerF (t : ℝ) ≤
      ∑ v ∈ V, shearerF (((V.filter (fun u => Gᶜ.Adj v u)).card : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => shearerF_antitone (Nat.cast_nonneg _) (by exact_mod_cast hdeg_le v hv)

  have hmain := hsum_ge.trans (hI_bound.trans hI_le_t)
  have hp : 0 ≤ C2 t := by unfold C2; positivity
  linarith [mul_le_mul_of_nonneg_right hmain hp, mul_le_mul_of_nonneg_left
    (shearer_linear (Nat.cast_nonneg t)) (Nat.cast_nonneg (α := ℝ) V.card)]

private lemma ramsey_step {j : ℕ} {C D : ℝ → ℝ}
    (hprev : ∀ V : Finset α, ∀ t : ℕ, CliqueBoundOn G V t → IndepBoundOn G V j →
      (V.card:ℝ) ≤ t*C t)
    (hD : ∀ t : ℕ, 0 ≤ D t)
    (hrec : ∀ t : ℝ, 1 + t*D t + (t+1)*C (t+1) = (t+1)*D (t+1))
    (t : ℕ) (W : Finset α) (htW : CliqueBoundOn G W t) (hiW : IndepBoundOn G W (j+1)) :
    (W.card:ℝ) ≤ t*D t := by
  induction t generalizing W with
  | zero =>
    have he : W = ∅ := by
      by_contra h
      obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr h
      have h1 := htW {v} (singleton_subset_iff.mpr hv) (fun a ha b hb hne => by
        simp at ha hb; exact (hne (ha.trans hb.symm)).elim)
      simp at h1
    simp [he]
  | succ t' ih =>
    by_cases hWe : W = ∅
    · rw [hWe, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (hD _)
    · obtain ⟨v, hvW⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
      let N_adj := W.filter (fun u => G.Adj v u)
      let N_non := W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
      have hpart : W.card = 1 + N_adj.card + N_non.card := by
        have hdisj1 : Disjoint ({v} : Finset α) N_adj :=
          Finset.disjoint_singleton_left.mpr (by simp [N_adj])
        have hdisj2 : Disjoint (insert v N_adj) N_non := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          have hu2' := (Finset.mem_filter.mp hu2).2
          rcases Finset.mem_insert.mp hu1 with rfl | huA
          · exact hu2'.1 rfl
          · exact hu2'.2 (Finset.mem_filter.mp huA).2
        have hunion : W = (insert v N_adj) ∪ N_non := by
          ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, N_adj, N_non]
          constructor
          · intro hu
            by_cases huv : u = v
            · exact Or.inl (Or.inl huv)
            · by_cases hadj : G.Adj v u
              · exact Or.inl (Or.inr ⟨hu, hadj⟩)
              · exact Or.inr ⟨hu, huv, hadj⟩
          · rintro ((rfl | ⟨hu, _⟩) | ⟨hu, _⟩) <;> assumption
        rw [hunion, Finset.card_union_of_disjoint hdisj2,
          Finset.card_insert_of_notMem (by simp [N_adj])]
        omega
      have ht_adj : CliqueBoundOn G N_adj t' := fun K hK hcl => by
        have hv_notK : v ∉ K := fun h => G.loopless.irrefl v (Finset.mem_filter.mp (hK h)).2
        have hcl' : FinsetIsClique G.Adj (insert v K) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haK <;> rcases Finset.mem_insert.mp hb with rfl | hbK
          · exact (hab rfl).elim
          · exact (Finset.mem_filter.mp (hK hbK)).2
          · exact G.symm.symm _ _ (Finset.mem_filter.mp (hK haK)).2
          · exact hcl a haK b hbK hab
        have hle := htW (insert v K) (Finset.insert_subset hvW
          (Finset.Subset.trans hK (Finset.filter_subset _ W))) hcl'
        rw [Finset.card_insert_of_notMem hv_notK] at hle; omega
      have hi_adj : IndepBoundOn G N_adj (j + 1) := fun I hI hind =>
        hiW I (Finset.Subset.trans hI (Finset.filter_subset _ W)) hind
      have ht_non : CliqueBoundOn G N_non (t' + 1) := fun K hK hcl =>
        htW K (Finset.Subset.trans hK (Finset.filter_subset _ W)) hcl
      have hi_non : IndepBoundOn G N_non (j) := fun I hI hind => by
        have hv_notI : v ∉ I := fun h => (Finset.mem_filter.mp (hI h)).2.1 rfl
        have hind' : FinsetIsIndep G.Adj (insert v I) := by
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbI
          · exact G.loopless.irrefl _
          · exact (Finset.mem_filter.mp (hI hbI)).2.2
          · intro hadj; exact (Finset.mem_filter.mp (hI haI)).2.2 (G.symm.symm _ _ hadj)
          · exact hind a haI b hbI
        have hle := hiW (insert v I) (Finset.insert_subset hvW
          (Finset.Subset.trans hI (Finset.filter_subset _ W))) hind'
        rw [Finset.card_insert_of_notMem hv_notI] at hle; omega
      have h1 := ih N_adj ht_adj hi_adj
      have h2 := hprev N_non (t'+1) ht_non hi_non
      rw [hpart]; push_cast at h2 ⊢
      linarith [hrec t']

lemma tier_three (V : Finset α) {t : ℕ} (ht : CliqueBoundOn G V t) (hi : IndepBoundOn G V 3) :
    (V.card:ℝ) ≤ t * C3 t :=
  ramsey_step G (C := C2) (D := C3) (fun W _ => tier_two G W)
    (fun _ => by unfold C3; positivity) (fun _ => by unfold C2 C3; ring) t V ht hi

lemma tier_four (V : Finset α) {t : ℕ} (ht : CliqueBoundOn G V t) (hi : IndepBoundOn G V 4) :
    (V.card:ℝ) ≤ t * C4 t :=
  ramsey_step G (C := C3) (D := C4) (fun W _ => tier_three G W)
    (fun _ => by unfold C4; positivity) (fun _ => by unfold C3 C4; ring) t V ht hi

end MaynardTaoAnalytic.Tail
