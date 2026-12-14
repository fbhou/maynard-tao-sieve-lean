module

public import MaynardTaoAnalytic.CountCells

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact energy of an active line and the transition to the
neighboring cell with one less active coordinate. -/
open Set
variable {n m : ℕ} {S : Finset (Fin n)} {t R : ℝ}

lemma keep_inactive (e : Listing S m) (j : Fin m) {x : Vec n}
    (hx : x ∈ inactive S t) (z : ℝ) :
    Function.update x (e j) z ∈ inactive S t := by
  intro i hi
  have hn : i ≠ (e j).val := fun h => hi (h.symm ▸ (e j).property)
  rw [Function.update_of_ne hn];exact hx i hi

lemma take_update (e : Listing S m) (j : Fin m) (x : Vec n) (z : ℝ) :
    takeHigh e t R (Function.update x (e j) z) =
      Function.update (takeHigh e t R x) j ((z-t)/R) := by
  ext i
  by_cases h : i = j
  · subst i;simp [takeHigh]
  have hn : (e i).val ≠ (e j).val := fun he => h (e.injective (Subtype.ext he))
  simp only [takeHigh,Function.update_of_ne hn,Function.update_of_ne h]

lemma cell_line (e : Listing S m) (j : Fin m) (hR : 0 < R) {x : Vec n}
    (hx : x ∈ inactive S t) (F : Vec m → ℝ) :
    line (e j) (cell e t R F) x = R*line j F (takeHigh e t R x) := by
  let G (z : ℝ) := F (Function.update (takeHigh e t R x) j z)
  have he (z : ℝ) : cell e t R F (Function.update x (e j) z) = G ((z-t)/R) := by
    rw [cell,indicator_of_mem (keep_inactive e j hx z),Function.comp_apply,take_update]
  simp only [line,he]
  rw [integral_sub_right_eq_self (fun z => G (z/R)) t]
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ:=(volume : Measure ℝ)) G hR.le
  simpa only [Module.finrank_self,pow_one,smul_eq_mul,div_eq_inv_mul] using h

theorem cell_energy_eq (e : Listing S m) (ht : 0 < t) (hR : 0 < R)
    (j : Fin m) (F : Vec m → ℝ) :
    energy (e j) (cell e t R F) = cellVolume n m t R * (R * energy j F) := by
  let G := fun z => R * (F z * line j F z)
  have he (x : Vec n) : cell e t R F x * line (e j) (cell e t R F) x = cell e t R G x := by
    by_cases hx : x ∈ inactive S t
    · rw [cell_line e j hR hx]
      simp only [cell,indicator_of_mem hx,Function.comp_apply,G];ring
    · simp [cell,hx]
  simp_rw [energy,he,cell_integral e ht hR]
  unfold G
  rw [integral_const_mul]

def dropListing (e : Listing S (m+1)) (j : Fin (m+1)) :
    Listing (S.erase (e j)) m :=
  Equiv.ofBijective (fun k => ⟨(e (j.succAbove k)).val,Finset.mem_erase.mpr
    ⟨fun h => j.succAbove_ne k (e.injective (Subtype.ext h)),(e _).property⟩⟩) (by
      constructor
      · intro a b h
        have he : (e (j.succAbove a)).val = (e (j.succAbove b)).val :=
          congrArg (fun z : ↥(S.erase (e j)) => z.val) h
        exact Fin.succAbove_right_inj.mp (e.injective (Subtype.ext he))
      · rintro ⟨x,hx⟩
        obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
        let y : ↥S := ⟨x,hx⟩
        have h : e.symm y ≠ j := fun h => hne (by rw [← h,Equiv.apply_symm_apply])
        obtain ⟨k,hk⟩ : ∃ k,j.succAbove k = e.symm y := by
          have aux (l : Fin (m+1)) (h : l ≠ j) : ∃ k,j.succAbove k = l := by
            revert h;refine j.succAboveCases ?_ ?_ l
            · exact fun h => (h rfl).elim
            · intro k _;exact ⟨k,rfl⟩
          exact aux _ h
        refine ⟨k,Subtype.ext ?_⟩
        change (e (j.succAbove k)).val = x
        rw [hk,Equiv.apply_symm_apply])

lemma low_line (e : Listing S (m+1)) (j : Fin (m+1)) (ht : 0 < t)
    {x : Vec n} (hx : x ∈ inactive S t) (G : Vec m → ℝ) :
    line (e j) (cell (dropListing e j) t R G) x =
      t * G (fun a => takeHigh e t R x (j.succAbove a)) := by
  let i := (e j).val
  let y := fun a => takeHigh e t R x (j.succAbove a)
  have he (s : ℝ) :
      cell (dropListing e j) t R G (Function.update x i s) =
        (Ico (0:ℝ) t).indicator (fun _ => G y) s := by
    by_cases hs : s ∈ Ico (0:ℝ) t
    · have h : Function.update x i s ∈ inactive (S.erase i) t := by
        intro k hk
        by_cases hn : k = i
        · rw [hn,Function.update_self];exact hs
        rw [Function.update_of_ne hn]
        exact hx k (fun hh => hk (Finset.mem_erase.mpr ⟨hn,hh⟩))
      have hy : takeHigh (dropListing e j) t R (Function.update x i s) = y := by
        ext k
        have hn : ((dropListing e j) k).val ≠ i :=
          (Finset.mem_erase.mp ((dropListing e j) k).property).1
        simp only [takeHigh,Function.update_of_ne hn];rfl
      rw [cell,indicator_of_mem h,indicator_of_mem hs,Function.comp_apply,hy]
    · have h : Function.update x i s ∉ inactive (S.erase i) t := by
        intro hv
        have h' := hv i (Finset.notMem_erase _ _)
        rw [Function.update_self] at h'
        exact hs h'
      rw [cell,indicator_of_notMem h,indicator_of_notMem hs]
  change (∫ s : ℝ,cell (dropListing e j) t R G (Function.update x i s)) = t*G y
  simp_rw [he,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal ht.le]

lemma marginal_overlap {F : Vec (m+1) → ℝ} {G : Vec m → ℝ}
    (hf : UnitTrial F) (hg : Regular G) (j : Fin (m+1)) :
    (∫ x, F x * G (fun a => x (j.succAbove a))) = overlap F G := by
  let Y (x : Vec (m+1)) := G (fun a => x (j.succAbove a))
  obtain ⟨B,hB,h⟩ := hg.bdd
  have hi : Integrable (fun x => F x * Y x) volume := by
    have hm : Measurable Y := hg.meas.comp (by fun_prop)
    refine (hf.toRegular.trial.int.const_mul B).mono'
      (hf.meas.mul hm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have ha : 0 ≤ Y x := hg.pos _
    rw [Real.norm_of_nonneg (mul_nonneg (hf.pos _) ha),mul_comm]
    exact mul_le_mul_of_nonneg_right (h _) (hf.pos _)
  change (∫ x, F x*Y x) = overlap F G
  rw [slice_integral j hi,integral_integral_swap (slice_integrable j hi)]
  simp only [Y,Fin.insertNth_apply_succAbove,integral_mul_const]
  unfold overlap marginal T_op
  rw [hf.toRegular.trial.extended]
  simp_rw [hf.sym.insert j]

theorem cell_overlap {F : Vec (m+1) → ℝ} {G : Vec m → ℝ} (hf : UnitTrial F)
    (hg : Regular G) (e : Listing S (m+1)) (ht : 0 < t) (hR : 0 < R)
    (j : Fin (m+1)) :
    (∫ x, cell e t R F x * line (e j) (cell (dropListing e j) t R G) x) =
      cellVolume n (m+1) t R * (t * overlap F G) := by
  let H := fun z : Vec (m+1) => t * (F z * G (fun a => z (j.succAbove a)))
  have he (x) : cell e t R F x * line (e j) (cell (dropListing e j) t R G) x =
      cell e t R H x := by
    by_cases hx : x ∈ inactive S t
    · rw [low_line e j ht hx]
      simp only [cell,indicator_of_mem hx,Function.comp_apply,H];ring
    · simp [cell,hx]
  simp_rw [he,cell_integral e ht hR]
  unfold H
  rw [integral_const_mul,marginal_overlap hf hg]

end
end MaynardTaoAnalytic.Rates
