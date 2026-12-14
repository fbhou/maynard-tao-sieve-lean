module

public import MaynardTaoAnalytic.MiddleCapTable
public import MaynardTaoAnalytic.SmallResidualStability
public import MaynardTaoAnalytic.RoundingLower

@[expose] public section

/-! Paper III. Reduction with the exact split between Certificates B and C.
Both complementary block tables are theorems. The three inputs below
describe the remaining lower bounds, sub-cap packing, and probability tail.
No numerical computation performed outside Lean is used as an axiom. -/
namespace MaynardTaoAnalytic
open Real Finset
open scoped Classical

noncomputable def krylovAnchor (n : ℕ) : ℝ :=
  if n = 20 then 3120/1000 else if n = 32 then 3504/1000 else 3593/1000

def KrylovBounds : Prop :=
  ∀ n ∈ ({20,32,36} : Finset ℕ), krylovAnchor n + 1/10000 ≤ Mk_val n

/-- Certificate B, below the cap. The size test is the exponential form
of the fiber test, including both the prefix and the residual weights. -/
def SubcapPacking : Prop :=
  ∀ r s : ℕ, 4 ≤ s → 5 ≤ r+s → r+s ≤ 36 →
    ∀ {k : ℕ} {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ → (∀ i, u i ≤ ((capData s).1:ℝ)/1000) →
    let v := Fin.append (fun _ : Fin r => (1:ℝ)) u
    ∃ n ∈ ({20,32,36} : Finset ℕ), r+s ≤ n ∧
      let L := krylovAnchor n - harmonicSum n + harmonicSum (r+s)
      0 ≤ L ∧ ∃ size : Fin (r+k) → ℝ,
        (∑ i ∈ univ.filter (fun i => 0 < v i), size i) ≤ 1 ∧
        ∀ i, 0 < v i → 0 < size i ∧ size i < 1 ∧
          1 ≤ size i * exp (L*(1-size i)/v i)

/-- Certificate C, below the cap. The 2w/3 factor is justified by the
rounding increment lemma. This condition still ranges over arbitrary graphs. -/
def SubcapTail : Prop :=
  ∀ r s : ℕ, 4 ≤ s → s ≤ 9999 → 37 ≤ r+s →
    ∀ {k : ℕ} {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      (∀ i, u i ≤ 1-4/(residualMultiplier s:ℝ)) →
      (∑ S ∈ univ.filter (fun S : Finset (Fin k) => s ≤ S.card),
        bernoulliSubsetWeight (fun i => qThresh (Mk_val (r+s-1)) (u i)) S *
          (1 + 2*((r+s:ℕ):ℝ)*((S.card-s:ℕ):ℝ)/3)) ≤ 666/1000

lemma krylov_propagation (ha : KrylovBounds) {n w : ℕ} (hn : n ∈ ({20,32,36} : Finset ℕ))
    (hw : w ≤ n) :
    krylovAnchor n - harmonicSum n + harmonicSum w + 1/10000 ≤ Mk_val w := by
  have h : Antitone (fun j => Mk_val j - harmonicSum j) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [harmonicSum_succ]
    linarith [Mk_val_increment_le_inv j]
  have hh : Mk_val n - harmonicSum n ≤ Mk_val w - harmonicSum w := h hw
  linarith [ha n hn]

lemma small_packing_bound (ha : KrylovBounds) (hb : SubcapPacking)
    (r s : ℕ) (hs : 4 ≤ s) (hw : r+s ≤ 36)
    {k : ℕ} {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) (hcap : ∀ i, u i ≤ ((capData s).1:ℝ)/1000) :
    M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) ≤
      Mk_val (r+s) - 1/10^6 * (Mk_val (r+s) - Mk_val (r+s-1)) := by
  have hinc : Mk_val (r+s) - Mk_val (r+s-1) ≤ 1 := by
    have h := Mk_val_increment_le_inv (r+s-1)
    have h' := h.trans (one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ ((r+s-1+1:ℕ):ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (r+s-1)]))
    rw [show r+s-1+1 = r+s by omega, div_one] at h'
    exact h'
  by_cases hw4 : r+s = 4
  · have hr : r = 0 := by omega
    have hs4 : s = 4 := by omega
    subst r; subst s
    rw [M_var_any_append_zero_left hu.1]
    have h := clique_four_with_light_bound k hΓ hcl hu (7/4)
      (Or.inr ⟨rfl, fun i => (hcap i).trans_lt (by norm_num [capData])⟩)
    have h4 : 384/217 ≤ Mk_val (0+4) := M4_ge_384_div_217
    linarith
  obtain ⟨n, hn, hle, hL, size, hsum, hsize⟩ := hb r s hs (by omega) hw hΓ hcl hu hcap
  have hv : ∀ i, 0 ≤ Fin.append (fun _ : Fin r => (1:ℝ)) u i := by
    intro i; refine Fin.addCases ?_ ?_ i <;> intro a <;> simp [hu.1]
  refine (M_var_any_le_of_fiber hv hL (fun i hi => ⟨(hsize i hi).1, (hsize i hi).2.1⟩)
    hsum ?_).trans (by linarith [krylov_propagation ha hn hle])
  intro i hi
  obtain ⟨hp, hlt, he⟩ := hsize i hi
  have hlog := (log_le_iff_le_exp (one_div_pos.mpr hp)).mpr ((div_le_iff₀ hp).mpr
    (by rw [mul_comm]; exact he))
  rw [le_div_iff₀ hi] at hlog
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hlt)]
  linarith

lemma tail_bound (hc : SubcapTail) (r s : ℕ) (hs : 4 ≤ s) (hs' : s ≤ 9999)
    (hw : 37 ≤ r+s) {k : ℕ} {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ)
    (hcap : ∀ i, u i ≤ 1-4/(residualMultiplier s:ℝ)) :
    M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) ≤
      Mk_val (r+s) - 1/10^6 * (Mk_val (r+s) - Mk_val (r+s-1)) := by
  let w := r+s
  let g := ((r+s+1:ℕ):ℝ) * (Mk_val (r+s) - Mk_val (r+s-1))
  have hg : 3 / (2*(w:ℝ)) ≤ g := by
    obtain ⟨n, hn⟩ : ∃ n, r+s = n+2 := ⟨r+s-2, by omega⟩
    unfold g w
    rw [hn, show n+2-1 = n+1 by omega]
    exact g_w_ge_three_halves_div_w (by omega : 36 ≤ n+1)
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast (by omega : 0 < w)
  have ht := hc r s hs hs' hw hΓ hcl hu hcap
  have hu1 (i) : u i ≤ 1 := (hcap i).trans (sub_le_self _ (by positivity))
  have hstep := threshold_rounding_bernoulli_bound (r := r) (s := s) (by omega) hu.1 hu1
    (E := 666/1000) (by
      refine le_trans ?_ ht
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
        (bernoulliSubsetWeight_nonneg (fun _ => qThresh_nonneg _ _)
          (fun i => qThresh_le_one (Mk_val_nonneg _) (hu1 i)) _)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hg).trans_eq ?_
      rw [div_div_eq_mul_div]
      unfold w; ring)
  have hΔ : Mk_val (r+s-1) ≤ Mk_val (r+s) := Mk_val_mono (by omega)
  linarith

/-- The two prefix regimes are matched at w=36/37. -/
theorem stability_from_packing_and_tail (ha : KrylovBounds) (hb : SubcapPacking) (hc : SubcapTail)
    (s : ℕ) (hs : 1 ≤ s) (r : ℕ) : ResidualStabilityAt (1/10^6) s r := by
  by_cases h1 : s = 1
  · subst s; exact residual_stability_one.atPrefix r
  by_cases h3 : s ≤ 3
  · exact (residual_stability_two_three (by omega) h3).atPrefix r
  by_cases hlarge : 10000 ≤ s
  · exact (residual_stability_ge_10000 s hlarge).atPrefix r
  have hs4 : 4 ≤ s := by omega
  have hs9 : s ≤ 9999 := by omega
  by_cases h36 : r+s ≤ 36
  · obtain ⟨h0, hlt, he⟩ := cap_endpoints_four_to_thirtysix hs4 (by omega)
    exact ⟨_, h0, hlt, he, fun _ _ hΓ hcl _ hu hcap =>
      small_packing_bound ha hb r s hs4 h36 hΓ hcl hu hcap⟩
  · obtain ⟨hm, _, he⟩ := cap_endpoints_four_to_9999 hs4 hs9
    have hm8 : (8:ℝ) ≤ residualMultiplier s := by exact_mod_cast hm
    have hd : 0 < 4/(residualMultiplier s:ℝ) := by positivity
    refine ⟨1-4/(residualMultiplier s:ℝ), sub_nonneg.mpr
      ((div_le_one (by linarith)).mpr (by linarith)), by linarith, ?_,
      fun _ _ hΓ hcl _ hu hcap => tail_bound hc r s hs4 hs9 (by omega) hΓ hcl hu hcap⟩
    rw [sub_sub_cancel]; exact he

theorem uniform_comparison_from_packing_and_tail
    (ha : KrylovBounds) (hb : SubcapPacking) (hc : SubcapTail)
    (k r s : ℕ) {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) ≤ Mk_val (r+s) :=
  uniform_comparison_of_prefix_caps (fun j hj t =>
    (stability_from_packing_and_tail ha hb hc j (by omega) t).toCap (by norm_num))
    k r s hΓ hcl hu

theorem clique_collapse_from_packing_and_tail
    (ha : KrylovBounds) (hb : SubcapPacking) (hc : SubcapTail)
    {n w : ℕ} {Γ : FinGraph (n+1)} (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n+1)), IsClique Γ K ∧ K.card = w) :
    M_graph Γ = Mk_val w :=
  universal_clique_collapse_of_prefix_caps (fun j hj t =>
    (stability_from_packing_and_tail ha hb hc j (by omega) t).toCap (by norm_num))
    hΓ hcl hex

theorem stab_membership_from_packing_and_tail
    (ha : KrylovBounds) (hb : SubcapPacking) (hc : SubcapTail)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n+1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w) {F : L2Simplex (n+1)} (hF : F ≠ 0) :
    (fun i : Fin (n+1) => J_func i F / (Mk_val w * ‖F‖^2)) ∈ STAB Γ :=
  universal_stab_membership_of_prefix_caps (fun j hj t =>
    (stability_from_packing_and_tail ha hb hc j (by omega) t).toCap (by norm_num))
    hw hΓ hcl hF


theorem uniform_stability_from_packing_and_tail
    (ha : KrylovBounds) (hb : SubcapPacking) (hc : SubcapTail)
    (s k r : ℕ) (hs : 1 ≤ s) {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcnt : (univ.filter (fun i : Fin k => t < u i)).card < s) :
    (1/10^6) * (Mk_val (r+s) - Mk_val (r+s-1)) * (1-t) ≤
      Mk_val (r+s) - M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) :=
  uniform_stability_of_prefix_certs (by norm_num) (by norm_num)
    (stability_from_packing_and_tail ha hb hc) s k r hs hΓ hcl hu ht0 ht1 hcnt

theorem maximizing_detectors_from_packing_and_tail
    (ha : KrylovBounds) (hb : SubcapPacking) (hc : SubcapTail)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n+1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n+1)), IsClique Γ K ∧ K.card = w)
    {u : Fin (n+1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var u = Mk_val w ↔ ∃ C : Finset (Fin (n+1)), IsClique Γ C ∧ C.card = w ∧ u = indVec C :=
  maximizing_detectors_of_prefix_certs (by norm_num) (by norm_num)
    (stability_from_packing_and_tail ha hb hc) hw hΓ hcl hex hu

end MaynardTaoAnalytic
