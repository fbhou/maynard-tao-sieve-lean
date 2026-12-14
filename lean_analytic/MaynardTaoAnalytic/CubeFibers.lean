module

public import MaynardTaoAnalytic.TensorBound
public import MaynardTaoAnalytic.LineScaling

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Fiberwise comparison of the symmetric marginal form on the cube.
The support of the trial supplies the exact interval length. -/
open Set Relative
variable {n : ℕ} {f : Vec (n+1) → ℝ} {y : Vec n}

def totalX (x : Vec n) := ∑ i,x i
def along (i : Fin (n+1)) (f : Vec (n+1) → ℝ) (y : Vec n) (t : ℝ) := f (i.insertNth t y)

lemma sum_insert (i : Fin (n+1)) (t : ℝ) (y : Vec n) :
    totalX (i.insertNth t y) = t+totalX y := by
  rw [totalX,Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,totalX]

lemma rem_insert (i : Fin (n+1)) (t : ℝ) (y : Vec n) :
    remLen (i.insertNth t y) = remLen y-t := by
  change 1-totalX _ = 1-totalX _-t
  rw [sum_insert];ring

lemma ins_update (i : Fin (n+1)) (t s : ℝ) (y : Vec n) :
    Function.update (i.insertNth (α:=fun _ => ℝ) t y) i s = i.insertNth s y := by
  ext j;refine i.succAboveCases ?_ ?_ j
  · simp
  intro l;rw [Function.update_of_ne (i.succAbove_ne l),Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_succAbove]

lemma along_off (hf : Fit 1 f) (i : Fin (n+1)) (y : Vec n) {t : ℝ}
    (ht : t ∉ Icc (0:ℝ) (remLen y)) : along i f y t = 0 := by
  by_contra h
  exact ht ((mem_simplex_insertNth i t y).mp (hf.supp _ h)).2

lemma along_int (hf : Fit 1 f) (i : Fin (n+1)) (hy : y ∈ unitCube n)
    {g : ℝ → ℝ} (hg : ∀ t,along i f y t = 0 → g t = 0) :
    (∫ t in I,g t) = ∫ t in Icc (0:ℝ) (remLen y),g t := by
  have hv : remLen y ≤ 1 := sub_le_self _ (Finset.sum_nonneg (fun j _ => (hy j trivial).1))
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (0:ℝ) (remLen y)
  · rw [indicator_of_mem ht,indicator_of_mem (Icc_subset_Icc_right hv ht)]
  rw [indicator_of_notMem ht]
  by_cases hu : t ∈ I
  · rw [indicator_of_mem hu,hg _ (along_off hf i y ht)]
  rw [indicator_of_notMem hu]

lemma interaction_bdd (hf : Fit 1 f) (i : Fin (n+1)) : BFn (interaction i f) := by
  let q := fun p : Vec (n+1) × ℝ => f (Function.update p.1 i p.2)
  let S := {p : Vec (n+1) × ℝ | p.2 ≤ remLen p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (by unfold remLen;fun_prop)
  have hb : BFn q := hf.toBFn.comp (replace_meas i)
  let W := fun x => ∫ t in I,S.indicator q (x,t)
  have hw : BFn W := (hb.cut hS).integrate uni
  let z := I.indicator (fun t => t)
  have hz : BFn z := BFn.nice ⟨measurable_id,continuousOn_id⟩
  have he : interaction i f = fun x => f x*W x-z (x i)*f x^2 := by
    ext x
    unfold interaction crossTerm
    by_cases h : f x = 0
    · simp [h]
    have hx : x ∈ simplex (n+1) := hf.supp x h
    have hi : (fun t => S.indicator q (x,t)) =
        (Iic (remLen x)).indicator (fun t => f (Function.update x i t)) := by
      ext t;by_cases ht : t ≤ remLen x <;> simp only [indicator,S,q,mem_ofPred_eq,mem_Iic,ht,↓reduceIte]
    have hs : I ∩ Iic (remLen x) = Icc 0 (remLen x) := by
      have hh : remLen x ≤ 1 := sub_le_self _ (Finset.sum_nonneg fun j _ => hx.1 j)
      ext t;simp only [I,mem_inter_iff,mem_Icc,mem_Iic];grind
    unfold W z
    rw [hi,setIntegral_indicator measurableSet_Iic,hs,
      indicator_of_mem (show x i ∈ I from simplex_subset_unitCube _ hx i trivial)]
  rw [he]
  exact (hf.toBFn.mul hw).sub ((hz.comp (measurable_pi_apply _)).mul hf.toBFn.sq)

lemma interaction_along (hf : Fit 1 f) (i : Fin (n+1)) (hy : y ∈ unitCube n) :
    (∫ t in I,interaction i f (i.insertNth t y)) = gain (remLen y) (along i f y) := by
  rw [along_int hf i hy (g:=fun t => interaction i f (i.insertNth t y)) (by
    intro t ht;change f (i.insertNth t y) = 0 at ht;simp [interaction,crossTerm,ht])]
  simp only [gain,interaction,crossTerm,rem_insert,ins_update,Fin.insertNth_apply_same,along]

lemma coeff_along (i : Fin (n+1)) (z : ℝ → ℝ) (g : Vec (n+1) → ℝ) (y : Vec n) (s : ℝ) :
    coefficient z i g (i.insertNth s y) = ip z (along i g y) := by
  simp only [coefficient,ins_update,ip,total1,along]

lemma cubewise {q r : Vec (n+1) → ℝ} (hq : BFn q) (hr : BFn r) (i : Fin (n+1))
    (hb : ∀ y ∈ unitCube n,
      (∫ t in I,q (i.insertNth t y)) ≤ ∫ t in I,r (i.insertNth t y)) :
    cube q ≤ cube r := by
  have h₁ (F : Vec (n+1) → ℝ) (hf : BFn F) : IntegrableOn
      (fun y : Vec n => ∫ t in I,F (i.insertNth t y)) (unitCube n) := by
    have he : Measurable (fun p : Vec n × ℝ => i.insertNth (α:=fun _ => ℝ) p.2 p.1) :=
      ((volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measurable).comp measurable_swap
    exact cube_int ((hf.comp he).integrate uni)
  rw [cube_slice hq i,cube_slice hr i]
  exact setIntegral_mono_on (h₁ _ hq) (h₁ _ hr) (unitCube_isCompact _).measurableSet hb

end
end MaynardTaoAnalytic.Low

