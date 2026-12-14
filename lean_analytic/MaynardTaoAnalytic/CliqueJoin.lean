module

public import MaynardTaoAnalytic.CliqueCollapse
public import MaynardTaoAnalytic.IncrementLimits
public import MaynardTaoAnalytic.ImplicitFormula

@[expose] public section

/-! The detector and exact implicit threshold for clique joins. -/
namespace MaynardTaoAnalytic
open Real Filter Finset Topology
open scoped Classical
noncomputable section

def cliqueJoin (r : ℕ) {h : ℕ} (G : FinGraph h) : FinGraph (r+h) where
  adj i j := i ≠ j ∧ ∀ a b : Fin h, i = Fin.natAdd r a → j = Fin.natAdd r b → G.adj a b

def halfJoin (r h : ℕ) : Fin (r+h) → ℝ :=
  Fin.append (fun _ : Fin r => (1:ℝ)) (fun _ : Fin h => (1/2:ℝ))

variable {h r s : ℕ} {G : FinGraph h}

lemma halfJoin_range (i : Fin (r+h)) : 0 < halfJoin r h i ∧ halfJoin r h i ≤ 1 := by
  refine Fin.addCases ?_ ?_ i <;> intro j <;> norm_num [halfJoin]

theorem cliqueJoin_simple (r : ℕ) (hG : IsSimpleFinGraph G) : IsSimpleFinGraph (cliqueJoin r G) :=
  ⟨fun _ _ h => ⟨h.1.symm,fun a b ha hb => hG.1 _ _ (h.2 b a hb ha)⟩,fun _ h => h.1 rfl⟩

theorem halfJoin_feasible (r : ℕ) (hG : IsSimpleFinGraph G) (hi : IndepBound G.adj 2) :
    halfJoin r h ∈ DetectorPolytope (cliqueJoin r G) := by
  refine ⟨fun i => (halfJoin_range i).1.le,fun I hI => ?_⟩
  by_cases hp : ∃ i ∈ I, ∀ a : Fin h, i ≠ Fin.natAdd r a
  · obtain ⟨i,hi',hip⟩ := hp
    have he : I = {i} := by
      ext j
      rw [mem_singleton]
      refine ⟨fun hj => ?_,by rintro rfl; exact hi'⟩
      by_contra hne
      exact hI i hi' j hj ⟨Ne.symm hne,fun a _ ha _ => (hip a ha).elim⟩
    rw [he,sum_singleton]
    exact (halfJoin_range _).2
  push Not at hp
  let K := univ.filter (fun a : Fin h => Fin.natAdd r a ∈ I)
  have hk : FinsetIsIndep G.adj K := by
    intro i hi' j hj hij
    have hne : Fin.natAdd r i ≠ Fin.natAdd r j := by
      intro he
      have he' : i = j := Fin.ext (by simpa using congrArg Fin.val he)
      subst j; exact hG.2 i hij
    refine hI _ (mem_filter.mp hi').2 _ (mem_filter.mp hj).2 ⟨hne,?_⟩
    intro a b ha hb
    have hi'' : i = a := Fin.ext (by simpa using congrArg Fin.val ha)
    have hj'' : j = b := Fin.ext (by simpa using congrArg Fin.val hb)
    rwa [← hi'',← hj'']
  have hh : I = K.image (Fin.natAdd r) := by
    ext i; rw [mem_image]
    refine ⟨fun hi => ?_,?_⟩
    · obtain ⟨j,hj⟩ := hp i hi
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj ▸ hi⟩,hj.symm⟩
    · rintro ⟨j,hj,rfl⟩; exact (mem_filter.mp hj).2
  have hc : (I.card:ℝ) ≤ 2 := by
    exact_mod_cast (show I.card ≤ 2 from hh ▸ (card_image_le.trans (hi K hk)))
  rw [sum_congr rfl (g := fun _ => (1/2:ℝ)) (fun i hi => by
    obtain ⟨a,rfl⟩ := hp i hi; simp [halfJoin]),sum_const,nsmul_eq_mul]
  linarith

theorem join_shearer (hG : IsSimpleFinGraph G) (hi : IndepBound G.adj 2)
    (hc : CliqueBound G.adj s) {d : ℕ} (hs : s ≤ d) (hd : exp 1 < (d:ℝ)) :
    (h:ℝ) ≤ s * ((d:ℝ) / (log d - 1)) := by
  let H : SimpleGraph (Fin h) := { Adj := G.adj, symm := ⟨hG.1⟩, loopless := ⟨hG.2⟩ }
  simpa using ramsey_indep_two_shearer H univ (fun K _ => hc K) (fun K _ => hi K) hs hd

def effectiveSize (r h : ℕ) : ℝ :=
  (r + √((r:ℝ)^2 + 4 * exp (-sieveConstant) * h))/2

lemma effectiveSize_spec (r h : ℕ) :
    r ≤ effectiveSize r h ∧
      effectiveSize r h ^ 2 = r * effectiveSize r h + exp (-sieveConstant) * h := by
  have h0 : 0 ≤ 4 * exp (-sieveConstant) * h := by positivity
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (r:ℝ)) h0)
  unfold effectiveSize
  constructor
  · have hl := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := (r:ℝ)^2) h0)
    rw [Real.sqrt_sq (Nat.cast_nonneg r)] at hl
    linarith
  · linarith

theorem halfJoin_root (r : ℕ) (hh : 0 < h) :
    ∑ i, exp (-(sieveConstant + log (effectiveSize r h)) / halfJoin r h i) =
      exp (-sieveConstant) := by
  let a := effectiveSize r h
  have ha : 0 < a := by unfold a effectiveSize; positivity
  have he : exp (-(sieveConstant + log a)) = exp (-sieveConstant) / a := by
    rw [neg_add,exp_add,exp_neg (log a),exp_log ha,div_eq_mul_inv]
  have he' : exp (-(sieveConstant + log a) / (1/2)) = (exp (-sieveConstant) / a)^2 := by
    rw [← he,← Real.exp_nat_mul];norm_num;ring_nf
  rw [Fin.sum_univ_add]
  simp only [halfJoin,Fin.append_left, Fin.append_right,div_one,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hid : a^2 = r*a + exp (-sieveConstant)*h := (effectiveSize_spec r h).2
  rw [he,he']
  field_simp
  linarith [congrArg (exp (-sieveConstant) * ·) hid]

end
end MaynardTaoAnalytic
