module

public import MeshGuard

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Continuity across seams and uniform control in the first variable. -/
variable {h b c : Tab} {p q x y K : ℝ}

lemma bounded_abs {z : ℝ} (hz : z ∈ Icc (-(3/10)) 10) : |z| ≤ 10 :=
  abs_le.mpr ⟨by linarith only [hz.1],hz.2⟩

lemma outside_cont (i : ℕ) : ContinuousOn (outside i) (Ici 5) := by
  have hc (c : ℝ) : ContinuousOn (fun p => c/p) (Ici 5) :=
    continuousOn_const.div continuousOn_id
      fun x hx => ne_of_gt (by linarith only [show 5 ≤ x from hx])
  unfold outside
  by_cases hi : i=0
  · simp only [ite_eq_left hi]
    exact (continuousOn_const (c:=(1:ℝ)/20)).inf (hc 1)
  by_cases hj : i<300
  · simpa only [ite_eq_right hi,ite_eq_left hj] using hc (-(54/100))
  simpa only [ite_eq_right hi,ite_eq_right hj] using
    (continuousOn_const (s:=Ici (5:ℝ)) (c:=(0:ℝ)))

lemma extend_cont (g : Guard h b c) (i : ℕ) : Continuous (extend h i) := by
  refine continuous_if_le (f:=fun x => x) (g:=fun _ => 5)
    (f':=fun p => line (h i) (80*p)) (g':=outside i) continuous_id' continuous_const
    ?_ (outside_cont i) ?_
  · exact ((line_cont (fun j => bounded_abs (g.range i j)) (by norm_num)).comp
      (continuous_const.mul continuous_id')).continuousOn
  intro x hx
  rw [hx,outside_match,line_cap (g.last i) (by norm_num)]

lemma line_joint {f : ℕ → ℝ → ℝ} (hf : ∀ i,Continuous (f i))
    (hb : ∀ i p,|f i p| ≤ K) (hk : 0 ≤ K) :
    Continuous (fun p : ℝ × ℝ => line (fun i => f i p.2) p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ht : Continuous (fun y : ℝ × ℝ => line (fun i => f i y.2) p.1) := by
    unfold line mix
    exact (continuous_const.mul ((hf _).comp continuous_snd)).add
      (continuous_const.mul ((hf _).comp continuous_snd))
  have hd : Tendsto (fun y : ℝ × ℝ => 2*K*|y.1-p.1|) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      (((continuous_fst.tendsto p).sub_const p.1).abs.const_mul (2*K))
  have hv : Tendsto (fun y : ℝ × ℝ =>
      line (fun i => f i y.2) y.1-line (fun i => f i y.2) p.1) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm _ hd
    intro y
    rw [Real.norm_eq_abs]
    exact slide_bdd (fun i => hb i y.2) hk _ _
  have h := hv.add (ht.tendsto p)
  rw [zero_add] at h
  exact h.congr fun y => sub_add_cancel _ _

lemma test_cont (g : Guard h b c) : Continuous (Function.uncurry (test h)) :=
  (line_joint (extend_cont g) (extend_abs g) (by norm_num)).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

lemma grid_cont (h : Tab) (hr : ∀ i j,h i j ∈ Icc (-(3/10)) 10) :
    Continuous (Function.uncurry (inside h)) := by
  let f := fun i p => line (h i) (80*p)
  have hf (i) : Continuous (f i) :=
    (line_cont (fun j => bounded_abs (hr i j)) (by norm_num)).comp
      (continuous_const.mul continuous_id')
  have hb (i p) : |f i p| ≤ 10 := bounded_abs (line_range (hr i) _)
  exact (line_joint hf hb (by norm_num)).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

end
end XorOpenProblems.PriceTable
