module

public import PriceBound
public import MaynardTaoAnalytic.LineScaling

@[expose] public section

namespace XorOpenProblems.DirectUpper
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The normalized weights on the finite simplex. No limiting model
or convergence of ground states is needed for this upper estimate. -/
open Finset
variable {n : ℕ} {h : Table} {C b m d : ℝ}

def slack (m : ℝ) (x : Vec n) := m*(1-∑ i,x i)
def shape (m : ℝ) (x : Vec n) := ∑ i, mark (m*x i)

def part (h : Table) (m b : ℝ) (i : Fin n) (x : Vec n) :=
  (b+m*x i+mark (m*x i)*h (slack m x) (shape m x))/
    (m+state h (slack m x) (shape m x))

lemma slack_mem (hm : 0 < m) {x : Vec n} (hx : x ∈ simplex n) :
    slack m x ∈ Icc 0 m := by
  have h₀ := Finset.sum_nonneg (s:=univ) fun j _ => hx.1 j
  exact ⟨mul_nonneg hm.le (sub_nonneg.mpr hx.2),mul_le_of_le_one_right hm.le
    (sub_le_self _ h₀)⟩

lemma shape_nn (hm : 0 < m) {x : Vec n} (hx : x ∈ simplex n) : 0 ≤ shape m x :=
  sum_nonneg (fun j _ => mark_pos (mul_nonneg hm.le (hx.1 j)))

lemma on_fiber (i : Fin (n+1)) (x : Vec n) (t : ℝ) :
    part h m b i (i.insertNth t x) =
    fee h b (slack m x) (shape m x) (m*t) /
      (m+state h (slack m x-m*t) (shape m x+mark (m*t))) := by
  have h₁ : slack m (i.insertNth t x) = slack m x-m*t := by
    rw [slack,slack,Fin.sum_insertNth];ring
  have h₂ : shape m (i.insertNth t x) = shape m x+mark (m*t) := by
    unfold shape
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,add_comm]
  rw [part,h₁,h₂,Fin.insertNth_apply_same,fee,coeff,mark]
  ring

lemma part_cont (hh : Regular h C) (hm : 0 < m)
    (i : Fin (n+1)) (x : Vec n) (hx : x ∈ simplex n) :
    ContinuousOn (fun t : ℝ => part h m b i (i.insertNth t x)) (Icc 0 (1-∑ j,x j)) := by
  simp_rw [on_fiber]
  have hn : Continuous (fun t => fee h b (slack m x) (shape m x) (m*t)) :=
    (hh.fee_cont _ _ _).comp (continuous_const.mul continuous_id')
  have hc := hh.hcont (fun t => slack m x-m*t) (fun t => shape m x+mark (m*t))
    (by fun_prop) (by fun_prop)
  have hd : Continuous (fun t => m+state h (slack m x-m*t) (shape m x+mark (m*t))) := by
    exact continuous_const.add ((continuous_const.sub (continuous_const.sub
      (continuous_const.mul continuous_id'))).add
      ((continuous_const.add (mark_cont.comp (continuous_const.mul continuous_id'))).mul hc))
  refine hn.continuousOn.div hd.continuousOn ?_
  intro t ht
  have h₁ := slack_mem hm hx
  have h₂ : 0 ≤ m*t := mul_nonneg hm.le ht.1
  exact (hh.state_pos (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht.2 hm.le))
    (add_nonneg (shape_nn hm hx) (mark_pos h₂)) ((sub_le_self _ h₂).trans h₁.2)).ne'

lemma part_meas (hh : Regular h C) (m b : ℝ) (i : Fin n) :
    Measurable (part h m b i) := by
  have hs : Continuous (slack (n:=n) m) := by unfold slack;fun_prop
  have hp : Continuous (shape (n:=n) m) := by unfold shape;fun_prop
  have ht : Measurable (fun x : Vec n => h (slack m x) (shape m x)) :=
    (hh.continuous.comp (hs.prodMk hp)).measurable
  have hx : Measurable (fun x : Vec n => m*x i) := by fun_prop
  exact ((measurable_const.add hx).add ((mark_cont.measurable.comp hx).mul ht)).div
    (measurable_const.add ((measurable_const.sub hs.measurable).add (hp.measurable.mul ht)))

lemma part_positive (hh : Regular h C) (hm : 0 < m) (hb : 0 < b)
    (i : Fin n) {x : Vec n} (hx : x ∈ simplex n) : 0 < part h m b i x := by
  have hs := slack_mem hm hx
  have hp := shape_nn hm hx
  have he := hh.state_pos hs.1 hp hs.2
  have hi : 0 ≤ m*x i := mul_nonneg hm.le (hx.1 i)
  have hd : mark (m*x i) ≤ shape m x := single_le_sum
    (f:=fun j => mark (m*x j)) (fun j _ => mark_pos (mul_nonneg hm.le (hx.1 j))) (mem_univ i)
  have ht := hh.guard _ _ _ hs.1 hp hi hd
  apply div_pos _ he
  rw [mark]
  linarith only [hb,hi,mul_le_mul_of_nonneg_left ht hi]

lemma part_sum (hh : Regular h C) (hm : 0 < m) (hb : (n:ℝ)*b = 1)
    {x : Vec n} (hx : x ∈ simplex n) : ∑ i,part h m b i x = 1 := by
  have hs := slack_mem hm hx
  have he := hh.state_pos hs.1 (shape_nn hm hx) hs.2
  unfold part
  rw [←Finset.sum_div,div_eq_iff he.ne',one_mul,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb,←mul_sum,←sum_mul]
  unfold state shape slack
  ring

lemma part_bound (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    (hb : 0 < b) (hl : log b ≤ -500) (hm : m = -log b + d)
    (i : Fin (n+1)) (x : Vec n) (hx : x ∈ simplex n) :
    (∫ t in Icc (0:ℝ) (1-∑ j,x j),(part h m b i (i.insertNth t x))⁻¹) ≤ m+error C b m := by
  have hm0 : 0 < m := by linarith
  have hs := slack_mem hm0 hx
  have hv := normalized_budget hh hd ht hb hl hs.1 (shape_nn hm0 hx) hm hs.2
  rw [slack,Low.scale_interval _ (sub_nonneg.mpr hx.2) hm0.le] at hv
  refine le_trans (le_of_eq ?_) ((mul_le_mul_iff_right₀ hm0).mp hv)
  apply integral_congr_ae
  filter_upwards with t
  rw [on_fiber,inv_div,ratio,slack]

def offer (n : ℕ) (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    (hb : 0 < b) (hl : log b ≤ -500) (hm : m = -log b + d) (hn : (↑(n+1:ℕ):ℝ)*b = 1) :
    Weights n (m+error C b m) where
  w := part h m b
  meas := part_meas hh m b
  pos := fun i _ hx => part_positive hh (by linarith : 0 < m) hb i hx
  total := fun _ hx => part_sum hh (by linarith : 0 < m) hn hx
  along := fun i x hx => part_cont hh (by linarith : 0 < m) i x hx
  bound := part_bound hh hd ht hb hl hm

end
end XorOpenProblems.DirectUpper
