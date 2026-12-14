module

public import MaynardTaoAnalytic.BoundaryControl

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A trial for two marked coordinates. Combining their values into
a single coordinate leaves all core fibers unchanged. -/
open Set
variable {n : ℕ} {F : Vec (n+1) → ℝ} {y : ℝ} {a : Fin n → ℝ}

def layer (F : Vec (n+1) → ℝ) (y : ℝ) (k : ℝ → ℝ) :=
  stack (fun t x => (Icc (0:ℝ) 1).indicator (fun t => k t * row F (t+y) x) t)

def splitTrial (F : Vec (n+1) → ℝ) (k : ℝ → ℝ → ℝ) :=
  stack (fun y x => (Icc (0:ℝ) 1).indicator (fun y => layer F y (k y) x) y)

lemma layer_row (F : Vec (n+1) → ℝ) (k : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : ℝ) :
    row (layer F y k) t = fun x => k t * row F (t+y) x := by
  rw [layer,row_stack];ext x;rw [indicator_of_mem ht]

lemma split_row (F : Vec (n+1) → ℝ) (k : ℝ → ℝ → ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    row (splitTrial F k) y = layer F y (k y) := by
  rw [splitTrial,row_stack];ext x;rw [indicator_of_mem hy]

lemma Fit.layer {k : ℝ → ℝ} (hf : Fit 1 F) (hk : BFn k) :
    Fit (1-y) (Relative.layer F y k) := by
  apply stack_fit
  · let s := {p : ℝ × Vec n | p.1 ∈ Icc (0:ℝ) 1}
    exact ((hk.comp (u:=Prod.fst (β:=Vec n)) measurable_fst).mul
      (hf.toBFn.rows (t:=fun p => p.1+y) (by fun_prop) measurable_snd)).cut
      (show MeasurableSet s from measurable_fst measurableSet_Icc)
  intro t x h
  have ht : t ∈ Icc (0:ℝ) 1 := by
    by_contra hh;rw [indicator_of_notMem hh] at h;exact h rfl
  rw [indicator_of_mem ht] at h
  exact ⟨ht.1,((hf.row (t+y)).widen (by linarith : 1-(t+y) ≤ 1-y-t)).supp _
    (right_ne_zero_of_mul h)⟩

lemma Fit.split {k : ℝ → ℝ → ℝ} (hf : Fit 1 F)
    (hk : BFn (fun p : ℝ × ℝ => k p.1 p.2)) : Fit 1 (splitTrial F k) := by
  apply stack_fit
  · let t : (ℝ × Vec (n+1)) → ℝ := fun p => p.2 (Fin.last n)
    let x : (ℝ × Vec (n+1)) → Vec n := fun p i => p.2 i.castSucc
    have hm : Measurable t := (measurable_pi_apply _).comp measurable_snd
    have hx : Measurable x := by unfold x;fun_prop
    have h₁ := hk.comp (measurable_fst.prodMk hm)
    have h₂ := hf.toBFn.rows (hm.add measurable_fst) hx
    exact ((h₁.mul h₂).cut (hm (measurableSet_Icc (a:=(0:ℝ)) (b:=1)))).cut
      (show MeasurableSet {p : ℝ × Vec (n+1) | p.1 ∈ Icc (0:ℝ) 1} from measurable_fst measurableSet_Icc)
  intro y x h
  have hy : y ∈ Icc (0:ℝ) 1 := by
    by_contra hh;rw [indicator_of_notMem hh] at h;exact h rfl
  rw [indicator_of_mem hy] at h
  have hky : BFn (k y) :=
    hk.comp (u:=fun t => (y,t)) (measurable_const.prodMk measurable_id)
  exact ⟨hy.1,(hf.layer (y:=y) hky).supp _ h⟩

end
end MaynardTaoAnalytic.Relative

