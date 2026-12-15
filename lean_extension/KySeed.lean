module

public import KyBounds

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Insert a coordinate in the last position. The inserted vector
itself is a bounded function supported on the unit simplex. -/
variable {n : ℕ} {B : ℝ}

def seedRow (B : ℝ) (u : Wave n) (t : ℝ) (X : Vec (n+3)) :=
  win B n t*u.raw ((1-t)⁻¹ • X)

def seed (B : ℝ) (u : Wave n) := stack (seedRow B u)

lemma seed_at (u : Wave n) (B t : ℝ) (X : Vec (n+3)) :
    seed B u ((Fin.last _).insertNth t X) = win B n t * u.raw ((1-t)⁻¹ • X) :=
  congrFun (row_stack (seedRow B u) t) X

lemma seed_fit (s : Large B n) (u : Wave n) : Fit 1 (seed B u) := by
  apply stack_fit
  · exact ((win_bdd B n).comp measurable_fst).mul
      (u.good.toBFn.comp (u:=fun p : ℝ × Vec (n+3) => (1-p.1)⁻¹ • p.2) (by fun_prop))
  intro t X hx
  have hh := win_cut s (left_ne_zero_of_mul hx)
  have hp : 0 < 1-t := by linarith only [hh.2,s.short]
  exact ⟨hh.1,(Bridge.inward_fit u.good hp).supp X (right_ne_zero_of_mul hx)⟩

lemma seed_row (B : ℝ) (u : Wave n) (t : ℝ) : row (seed B u) t = seedRow B u t :=
  row_stack _ _

lemma restrict_perm {j : ℕ} (σ : Equiv.Perm (Fin (j+1)))
    (h : σ (Fin.last _) = Fin.last _) :
    ∃ τ : Equiv.Perm (Fin j),∀ i,σ i.castSucc = (τ i).castSucc := by
  have he (i : Fin j) : σ i.castSucc ≠ Fin.last j := by
    rw [←h]
    exact σ.injective.ne (Fin.castSucc_ne_last _)
  let f := fun i : Fin j => (σ i.castSucc).castPred (he i)
  have hf (i : Fin j) : (f i).castSucc = σ i.castSucc := Fin.castSucc_castPred _ _
  have hi : Function.Injective f := by
    intro i k h
    exact Fin.castSucc_injective j (σ.injective ((hf i).symm.trans
      ((congrArg Fin.castSucc h).trans (hf k))))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),
    fun i => (hf i).symm⟩

lemma seed_invariant (B : ℝ) (u : Wave n) (X : Vec (n+4)) (σ : Equiv.Perm (Fin (n+4)))
    (h : σ (Fin.last _) = Fin.last _) :
    seed B u (X ∘ σ) = seed B u X := by
  obtain ⟨τ,hτ⟩ := restrict_perm σ h
  simp only [seed,stack,seedRow,Function.comp_apply,h]
  have hx : (fun i : Fin (n+3) => X (σ i.castSucc)) =
      (fun i : Fin (n+3) => X i.castSucc) ∘ τ := by
    ext i;simp [hτ]
  rw [hx]
  apply congrArg (win B n (X (Fin.last _)) * ·)
  exact u.sym ((1-X (Fin.last _))⁻¹ • (fun i : Fin (n+3) => X i.castSucc)) τ

def place (B : ℝ) (u : Wave n) (i : Fin (n+4)) (X : Vec (n+4)) :=
  seed B u (X ∘ Equiv.swap (Fin.last _) i)

lemma place_last (B : ℝ) (u : Wave n) : place B u (Fin.last _) = seed B u := by
  ext X;simp [place]

lemma place_perm (B : ℝ) (u : Wave n) (i : Fin (n+4))
    (σ : Equiv.Perm (Fin (n+4))) (X : Vec (n+4)) :
    place B u i (X ∘ σ) = place B u (σ i) X := by
  let d := Fin.last (n+3)
  let a := Equiv.swap d i
  let b := Equiv.swap d (σ i)
  let e := (a.trans σ).trans b.symm
  have he : e d = d := by simp [e,a,b]
  have hh : (X ∘ b) ∘ e = (X ∘ σ) ∘ a := by
    ext j;simp [e]
  exact (congrArg (seed B u) hh).symm.trans (seed_invariant B u _ e he)

lemma place_fit (s : Large B n) (u : Wave n) (i : Fin (n+4)) :
    Fit 1 (place B u i) := by
  let σ := Equiv.swap (Fin.last (n+3)) i
  refine ⟨(seed_fit s u).toBFn.comp (u:=fun X => X ∘ σ) ?_,fun X h =>
    (simplex_perm_mem σ X).mp ((seed_fit s u).supp _ h)⟩
  exact Measurable.of_eval (fun j => measurable_pi_apply (σ j))

def atPos (B : ℝ) (u : Wave n) (i : Fin (n+4)) := vector (place B u i)

lemma axis_perm (s : Large B n) (u : Wave n) (i : Fin (n+4))
    (σ : Equiv.Perm (Fin (n+4))) :
    permL2 σ (atPos B u i) = atPos B u (σ i) := by
  unfold atPos
  rw [vector_eq (place_fit s u i),vector_eq (place_fit s u (σ i))]
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ (place_fit s u i).trial.lift,
    (permL2_measurePreserving σ).quasiMeasurePreserving.ae (place_fit s u i).trial.ae,
    (place_fit s u (σ i)).trial.ae] with X ha hb hc
  exact ha.trans (hb.trans ((place_perm _ _ _ _ _).trans hc.symm))

end
end XorOpenProblems.Ky
