module

public import Mathlib.MeasureTheory.Integral.Pi
public import MaynardTaoAnalytic.FineGrid

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Product densities on the full orthant. A truncated one-coordinate
density has uniform quantile on [0,d]. -/
open Set
variable {n : ℕ} {b d q : ℝ}

def density (b : ℝ) (x : Vec n) := ∏ i,shape b (x i)^2
def coord (b d t : ℝ) := shape b t^2 * event (Iic d) (quantile b t)/d
def law (b : ℝ) (d : Vec n) (x : Vec n) := ∏ i,coord b (d i) (x i)

lemma density_nonneg (b : ℝ) (x : Vec n) : 0 ≤ density b x :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma density_int (hb : 0 < b) (n : ℕ) : Integrable (density (n:=n) b) :=
  Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun _ t => shape b t^2)
    (fun _ => (shape_norm hb).1)

lemma density_one (hb : 0 < b) (n : ℕ) : (∫ x : Vec n,density b x) = 1 := by
  unfold density
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin n => ℝ)
    (fun _ t => shape b t^2)]
  simp only [(shape_norm hb).2,Finset.prod_const_one]

lemma coord_nonneg (hd : 0 < d) (b t : ℝ) : 0 ≤ coord b d t :=
  div_nonneg (mul_nonneg (sq_nonneg _) ((event_band measurableSet_Iic).range _).1) hd.le

lemma coord_int (hb : 0 < b) (d : ℝ) : Integrable (coord b d) :=
  ((event_band (measurableSet_Iic (a:=d))).shape_int hb).div_const d

lemma coord_one (hb : 0 < b) (hd : 0 < d) (hd1 : d ≤ 1) :
    (∫ t,coord b d t) = 1 := by
  unfold coord
  rw [integral_div,quantile_change hb]
  exact (congrArg (· / d) (event_mean ⟨hd.le,hd1⟩)).trans (div_self hd.ne')

lemma coord_hit (hb : 0 < b) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) :
    (∫ t,coord b d t * hit b q t) = min q d/d := by
  have he (t : ℝ) : coord b d t * hit b q t =
      shape b t^2 * event (Iic (min q d)) (quantile b t)/d := by
    unfold coord hit event
    by_cases ht : quantile b t ≤ d <;> by_cases ht' : quantile b t ≤ q <;>
      simp [ht,ht',le_min_iff]
  simp_rw [he]
  rw [integral_div,quantile_change hb]
  exact congrArg (· / d) (event_mean ⟨le_min hq hd.le,(min_le_right _ _).trans hd1⟩)

structure Cut (d : Vec n) : Prop where
  pos : ∀ i,0 < d i
  bound : ∀ i,d i ≤ 1

lemma Cut.nonneg {v : Vec n} (hv : Cut v) (b : ℝ) (x : Vec n) : 0 ≤ law b v x :=
  Finset.prod_nonneg fun i _ => coord_nonneg (hv.pos i) _ _

lemma Cut.int {v : Vec n} (_hv : Cut v) (hb : 0 < b) : Integrable (law b v) :=
  Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun i => coord b (v i)) (fun _ => coord_int hb _)

lemma Cut.prob {v : Vec n} (hv : Cut v) (hb : 0 < b) : (∫ x,law b v x) = 1 := by
  unfold law
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : Fin n => ℝ) (fun i => coord b (v i))]
  simp only [fun i => coord_one hb (hv.pos i) (hv.bound i),Finset.prod_const_one]

lemma Cut.support {v : Vec n} (_hv : Cut v) {x : Vec n} (hx : law b v x ≠ 0) (i : Fin n) :
    0 ≤ x i ∧ quantile b (x i) ≤ v i := by
  have h := (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  constructor
  · by_contra hh
    simp [coord,shape,hh] at h
  by_contra hh
  simp [coord,event,hh] at h

lemma Cut.le {v : Vec n} (hv : Cut v) (b : ℝ) (x : Vec n) :
    law b v x * (∏ i,v i) ≤ density b x := by
  rw [law,← Finset.prod_mul_distrib,density]
  refine finset_prod_le_prod_nonneg _ (fun i _ =>
    mul_nonneg (coord_nonneg (hv.pos i) _ _) (hv.pos i).le) ?_
  intro i _
  rw [coord,div_mul_cancel₀ _ (hv.pos i).ne']
  exact mul_le_of_le_one_right (sq_nonneg _) ((event_band measurableSet_Iic).range _).2

end
end MaynardTaoAnalytic.Gap

