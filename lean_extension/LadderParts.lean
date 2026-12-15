module

public import LadderSectors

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

/-! Collapse each cell by the root of its squared integral over the
small variables. -/
variable {n j k : ℕ} {F : Vec n → ℝ} {T a η w : ℝ}

def parts (a : ℝ) (F : Vec n → ℝ) : Profile :=
  fun j X => √(n.choose j:ℝ)*√(averaged a (fun x => F x^2) j X)

lemma sym_sq (h : Sym F) : Sym (fun x => F x^2) :=
  fun x σ => congrArg (·^2) (h x σ)

lemma parts_pos (a : ℝ) (F : Vec n → ℝ) (j : ℕ) (X : Vec j) : 0 ≤ parts a F j X :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

lemma parts_off (hj : n < j) : parts a F j = fun _ => 0 := by
  ext X
  simp [parts,Nat.choose_eq_zero_of_lt hj]

lemma parts_eq (hf : Sym F) (e : Layout j k n) {X : Vec j} (hx : X ∈ hard j a) :
    parts a F j X = √(n.choose j:ℝ)*√(∫ Z in soft k a,F (pack e X Z)^2) := by
  rw [parts,averaged_eq (sym_sq hf) e,indicator_of_mem hx]

lemma parts_big {X : Vec j} (hx : parts a F j X ≠ 0) : X ∈ hard j a := by
  by_contra h
  simp [parts,averaged,h] at hx

lemma parts_witness (hs : Sym F) {X : Vec j} (hx : parts a F j X ≠ 0) :
    ∃ (k : ℕ) (e : Layout j k n) (Z : Vec k),Z ∈ soft k a ∧ F (pack e X Z) ≠ 0 := by
  have hj : j ≤ n := le_of_not_gt (fun h => hx (congrFun (parts_off h) _))
  let e := layout (Nat.add_sub_of_le hj)
  rw [parts_eq hs e (parts_big hx)] at hx
  refine ⟨_,e,?_⟩
  by_contra! hz
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun Z h => by rw [hz Z h,zero_pow two_ne_zero]),
    Real.sqrt_zero,mul_zero] at hx
  exact hx rfl

lemma bfn_sqrt {α : Type} [MeasurableSpace α] {f : α → ℝ} (h : BFn f) :
    BFn (fun x => √(f x)) := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨h.meas.sqrt,_,sqrt_nonneg B,fun x => ?_⟩
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_sqrt ((le_abs_self _).trans (hb _))

lemma parts_bfn (hb : BFn F) (a : ℝ) (j : ℕ) : BFn (parts a F j) := by
  by_cases h : j ≤ n
  · let e := layout (Nat.add_sub_of_le h)
    have hv := ((hb.sq.comp (pack_meas e)).integrate (volume.restrict (soft (n-j) a))).cut
      (hard_meas j a)
    have he : averaged a (fun x => F x^2) j =
        (hard j a).indicator (fun X => ∫ Z in soft (n-j) a,F (pack e X Z)^2) := by
      ext X;rw [averaged,dite_eq_left h]
    unfold parts
    rw [he]
    exact (BFn.const _).mul (bfn_sqrt hv)
  rw [parts_off (lt_of_not_ge h)]
  exact BFn.const _

lemma parts_sym (hs : Sym F) (a : ℝ) (j : ℕ) : Sym (parts a F j) := by
  intro X σ
  by_cases h : j ≤ n
  · let e := layout (Nat.add_sub_of_le h)
    have hv : X ∘ σ ∈ hard j a ↔ X ∈ hard j a := by
      constructor
      · intro hx i
        simpa using hx (σ.symm i)
      exact fun hx i => hx _
    by_cases hx : X ∈ hard j a
    · rw [parts_eq hs e (hv.mpr hx),parts_eq hs e hx]
      simp_rw [show ∀ Z,F (pack e (X ∘ σ) Z) = F (pack e X Z) from
        fun Z => pack_sym_left hs e Z X σ]
    rw [not_ne_iff.mp (mt parts_big hx),not_ne_iff.mp (mt parts_big (mt hv.mp hx))]
  rw [parts_off (lt_of_not_ge h)]

lemma parts_sectors {R : ℝ} (ht : Test T F) (ha : 0 < a) (hr : 0 < R)
    (hu : ∀ x,F x ≠ 0 → (∑ i,x i) ≤ R+spent a x) :
    Sectors a R (parts a F) := by
  refine ⟨ha,hr,fun j => ⟨⟨parts_bfn ht.toBFn a j,?_⟩,
    parts_sym ht.sym _ _,parts_pos a F j⟩,fun _ _ h => parts_big h⟩
  intro X hx
  obtain ⟨k,e,Z,hz,hf⟩ := parts_witness ht.sym hx
  have hh := hu _ hf
  have hb := parts_big hx
  rw [pack_total,spent_pack e hb hz] at hh
  exact ⟨fun i => ha.le.trans (hb i),by linarith⟩

lemma windowed_parts {F : Vec (n+1) → ℝ} (hf : Windowed T a η w F) (ha : 0 < a) (he : 0 < η) :
    Sectors a (T+2*η-w) (parts a F) := by
  refine parts_sectors hf.toTest ha (by linarith [hf.index.2]) ?_
  intro x hx
  linarith only [(hf.supp x hx).2,(hf.band x hx).2,he]

lemma averaged_sq_nn (a : ℝ) (F : Vec n → ℝ) (j : ℕ) (X : Vec j) :
    0 ≤ averaged a (fun x => F x^2) j X := by
  unfold averaged
  split
  · exact Set.indicator_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _) _
  exact le_rfl

lemma parts_mass (a : ℝ) (F : Vec n → ℝ) (j : ℕ) :
    mass (parts a F j) = (n.choose j:ℝ)*(∫ X,averaged a (fun x => F x^2) j X) := by
  rw [mass,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  rw [parts,mul_pow,sq_sqrt (by positivity),sq_sqrt (averaged_sq_nn _ _ _ _)]

lemma parts_range (ht : Test T F) (a : ℝ) :
    mass F = ∑ j ∈ Finset.range (n+1),mass (parts a F j) := by
  simp_rw [parts_mass]
  exact divide (sym_sq ht.sym) ht.toFit.square
    (fun x h => (ht.supp x (by simpa using h)).1) _

theorem parts_size (ht : Test T F) (a : ℝ) : size (parts a F) = mass F := by
  rw [parts_range ht a]
  refine tsum_eq_sum fun j hj => ?_
  have hv : n < j := by rw [Finset.mem_range] at hj; omega
  simp [parts_off hv,mass]

end
end XorOpenProblems.Ladder
