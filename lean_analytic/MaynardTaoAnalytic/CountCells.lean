module

public import MaynardTaoAnalytic.ChainQuality

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Level trials at a common radius. A cell carries a translated
copy of a trial on its active coordinates. The other coordinates are
uniform on the half-open interval [0,t). -/
open Set
variable {n m : ℕ} {S : Finset (Fin n)} {t R : ℝ}

def inactive (S : Finset (Fin n)) (t : ℝ) : Set (Vec n) :=
  {x | ∀ i ∉ S, x i ∈ Ico 0 t}

abbrev Listing (S : Finset (Fin n)) (m : ℕ) := Fin m ≃ ↥S

def takeHigh (e : Listing S m) (t R : ℝ) (x : Vec n) : Vec m :=
  fun j => (x (e j) - t)/R

def cell (e : Listing S m) (t R : ℝ) (F : Vec m → ℝ) :=
  (inactive S t).indicator (F ∘ takeHigh e t R)

def cellVolume (n m : ℕ) (t R : ℝ) := t^(n-m) * R^m

lemma inactive_meas (S : Finset (Fin n)) (t : ℝ) : MeasurableSet (inactive S t) := by
  have he : inactive S t = ⋂ i : Fin n, ⋂ _ : i ∉ S, {x : Vec n | x i ∈ Ico (0:ℝ) t} := by
    ext;simp [inactive]
  rw [he];exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_Ico.preimage (measurable_pi_apply _)

lemma order_card (e : Listing S m) : S.card = m := by
  simpa using Fintype.card_congr e.symm

lemma cell_integral (e : Listing S m) (ht : 0 < t) (hR : 0 < R) (F : Vec m → ℝ) :
    (∫ x, cell e t R F x) = cellVolume n m t R * ∫ x, F x := by
  let P (i : Fin n) := i ∈ S
  let _ : Fintype (Subtype P) := Subtype.fintype P
  let A := {i // P i}
  let B := {i : Fin n // ¬P i}
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) P
  have hE : MeasurePreserving E volume volume := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) P
  let ea : Fin m ≃ A := e
  let σ := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) ea.symm
  have hσ : MeasurePreserving σ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) ea.symm
  let U (x : A → ℝ) := F (fun j => (x (e j)-t)/R)
  let V (y : B → ℝ) := (Set.pi Set.univ (fun _ : B => Ico (0:ℝ) t)).indicator (fun _ => (1:ℝ)) y
  have hdx (x : Vec n) : U (E x).1 * V (E x).2 = cell e t R F x := by
    have hiff : (E x).2 ∈ Set.pi Set.univ (fun _ : B => Ico (0:ℝ) t) ↔ x ∈ inactive S t :=
      ⟨fun h i hi => h ⟨i,hi⟩ trivial,fun h i _ => h i.val i.property⟩
    unfold V cell
    by_cases h : x ∈ inactive S t
    · rw [indicator_of_mem (hiff.mpr h),indicator_of_mem h,mul_one];rfl
    · rw [indicator_of_notMem (mt hiff.mp h),indicator_of_notMem h,mul_zero]
  have hU : (∫ x,U x) = R^m * ∫ z,F z := by
    let H (x : Vec m) := F (fun j => (x j-t)/R)
    have he : U = fun x => H (σ x) := by
      ext x;unfold H U
      have hu : σ x = fun j => x (e j) := by
        ext j;simp [σ,ea,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
      rw [hu]
    rw [he,hσ.integral_comp',Empirical.shift_integral t hR H]
    have hinv (x : Vec m) : H (shift t R x) = F x := by
      unfold H
      congr 1;ext j;rw [shift,add_sub_cancel_right,mul_div_cancel_left₀ _ hR.ne']
    simp_rw [hinv]
  have hV : (∫ y,V y) = t^(n-m) := by
    have hB : Fintype.card B = n-m := by
      have hc := Fintype.card_subtype_compl P
      have hc' : Fintype.card {i // P i} = m := by
        simpa using Fintype.card_congr ea.symm
      rw [hc',Fintype.card_fin] at hc
      exact hc
    unfold V
    rw [integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico),setIntegral_const,
      smul_eq_mul,mul_one,Measure.real]
    change (Measure.pi (fun _ : B => (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ : B => Ico (0:ℝ) t))).toReal = _
    rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,hB,Real.volume_Ico,sub_zero,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le]
  simp_rw [← hdx]
  rw [hE.integral_comp' (g:=fun p => U p.1 * V p.2),Measure.volume_eq_prod,integral_prod_mul,
    hU,hV,cellVolume]
  ring

lemma listing_exists (h : S.card = m) : Nonempty (Listing S m) :=
  ⟨(Fintype.equivFinOfCardEq (by simpa using h : Fintype.card (↥S) = m)).symm⟩

lemma listing_sum (e : Listing S m) (x : Vec n) :
    ∑ i ∈ S,x i = ∑ j,x (e j) := by
  rw [← Finset.sum_attach]
  exact Fintype.sum_equiv e.symm _ _ (fun i => by simp)

lemma cell_inside {F : Vec m → ℝ} {e : Listing S m} {x : Vec n} (h : cell e t R F x ≠ 0) :
    x ∈ inactive S t ∧ F (takeHigh e t R x) ≠ 0 := by
  have hs : x ∈ inactive S t := by by_contra hx;exact h (indicator_of_notMem hx _)
  exact ⟨hs,by simpa only [cell,indicator_of_mem hs,Function.comp_apply] using h⟩

lemma cell_active {F : Vec m → ℝ} (hf : Regular F) (hR : 0 < R)
    {e : Listing S m} {x : Vec n} (h : cell e t R F x ≠ 0) (i : Fin n) (hi : i ∈ S) :
    t ≤ x i := by
  have hp := (hf.supp _ (cell_inside h).2).1 (e.symm ⟨i,hi⟩)
  simp only [takeHigh,Equiv.apply_symm_apply] at hp
  rw [le_div_iff₀ hR,zero_mul] at hp
  exact sub_nonneg.mp hp

theorem cell_regular {F : Vec m → ℝ} (hf : Regular F) (e : Listing S m) (ht : 0 < t)
    (hR : 0 < R) (hcap : R+n*t ≤ 1) : Regular (cell e t R F) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  refine ⟨(hf.meas.comp (show Measurable (takeHigh e t R) by unfold takeHigh;fun_prop)).indicator
    (inactive_meas _ _),fun x hx => ?_,fun x => ?_,⟨B,hB,fun x => ?_⟩⟩
  · obtain ⟨hi,hh⟩ := cell_inside hx
    have hy := hf.supp _ hh
    refine ⟨fun i => ?_,?_⟩
    · by_cases hm : i ∈ S
      · exact ht.le.trans (cell_active hf hR hx i hm)
      · exact (hi i hm).1
    · have hsum : ∑ i ∈ S, x i ≤ R + (m:ℝ)*t := by
        rw [listing_sum e]
        have he := hy.2
        simp only [takeHigh,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_le_one hR] at he
        linarith
      have hsum' := Finset.sum_le_sum (s:=Sᶜ) (fun i h => (hi i (Finset.mem_compl.mp h)).2.le)
      rw [Finset.sum_const,nsmul_eq_mul] at hsum'
      have he : (Sᶜ.card:ℝ)+m = n := by
        rw [add_comm,← order_card e]
        exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin _)
      rw [← Finset.sum_add_sum_compl S]
      linarith [congrArg (· * t) he]
  · unfold cell
    by_cases hx : x ∈ inactive S t
    · rw [indicator_of_mem hx];exact hf.pos _
    · rw [indicator_of_notMem hx]
  · unfold cell
    by_cases hx : x ∈ inactive S t
    · rw [indicator_of_mem hx];exact h _
    · rw [indicator_of_notMem hx];exact hB

lemma ordered_cell {F : Vec m → ℝ} (hs : Sym F) (e e' : Listing S m) :
    cell e t R F = cell e' t R F := by
  have hh (x : Vec n) : takeHigh e t R x = takeHigh e' t R x ∘ e.trans e'.symm := by
    ext j;simp [takeHigh]
  ext x
  unfold cell
  by_cases hx : x ∈ inactive S t
  · rw [indicator_of_mem hx,indicator_of_mem hx,Function.comp_apply,Function.comp_apply,hh,hs]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

lemma cell_mass {F : Vec m → ℝ} (hf : UnitTrial F) (e : Listing S m) (ht : 0 < t)
    (hR : 0 < R) : mass (cell e t R F) = cellVolume n m t R := by
  have hh (x : Vec n) : cell e t R F x ^2 = cell e t R (fun z => F z^2) x := by
    by_cases hx : x ∈ inactive S t <;> simp [cell,hx]
  simp_rw [mass,hh,cell_integral e ht hR]
  rw [show (∫ z,F z^2) = 1 from hf.unit,mul_one]

end
end MaynardTaoAnalytic.Rates
