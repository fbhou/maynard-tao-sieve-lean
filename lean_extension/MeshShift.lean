module

public import MeshLine

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! If a linear interpolant is shifted and sampled on a second grid,
the only interpolation error is a multiple of one second difference. -/
structure Below (g f : ℕ → ℝ) (stop : ℕ := 0) : Prop where
  le : ∀ i,g i ≤ f i
  middle : ∀ i : ℕ,stop=0 ∨ i+1 < stop → 2*g (i+1) ≤ 4*f (i+1)-f i-f (i+2)

variable {stop : ℕ} {f g : ℕ → ℝ} {u t a : ℝ}

lemma early (h : Below g f stop) (i : ℕ) (hc : stop=0 ∨ i+1 < stop) (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (he : u+t ≤ 1) :
    mix t (mix u (g i) (g (i+1))) (mix u (g (i+1)) (g (i+2))) ≤
      mix (u+t) (f i) (f (i+1)) := by
  have hm : 0 ≤ u+t-4*u*t := by
    linarith only [sq_nonneg (u-t),mul_le_mul_of_nonneg_right he (add_nonneg hu.1 ht.1)]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (h.le i)
      (mul_nonneg (weights ht).2 (weights hu).2),
    mul_le_mul_of_nonneg_left (h.le (i+2)) (mul_nonneg hu.1 ht.1),
    mul_le_mul_of_nonneg_left (h.middle i hc) (mul_nonneg hu.1 ht.1),
    mul_le_mul_of_nonneg_left (h.le (i+1)) hm]

lemma late (h : Below g f stop) (i : ℕ) (hc : stop=0 ∨ i+1 < stop) (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (he : 1 ≤ u+t) :
    mix t (mix u (g i) (g (i+1))) (mix u (g (i+1)) (g (i+2))) ≤
      mix (u+t-1) (f (i+1)) (f (i+2)) := by
  have hi : 1-u+(1-t) ≤ 1 := by linarith only [he]
  have hm : 0 ≤ 1-u+(1-t)-4*(1-u)*(1-t) := by
    linarith only [sq_nonneg (u-t),mul_le_mul_of_nonneg_right hi
      (add_nonneg (weights hu).2 (weights ht).2)]
  have hh := mul_nonneg (weights ht).2 (weights hu).2
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (h.le i) hh,
    mul_le_mul_of_nonneg_left (h.le (i+2)) (mul_nonneg hu.1 ht.1),
    mul_le_mul_of_nonneg_left (h.middle i hc) hh,
    mul_le_mul_of_nonneg_left (h.le (i+1)) hm]

lemma Below.shiftTo (h : Below g f stop) (ha : 0 ≤ a) (hc : stop=0 ∨ a+1 ≤ stop) (ht : t ∈ Icc 0 1) :
    mix t (line g a) (line g (a+1)) ≤ line f (a+t) := by
  let i := idx a
  let u := frac a
  have hu : u ∈ Icc 0 1 := frac_mem _
  have he : (i:ℝ)+u = a := frac_eq ha
  have hh : a+1 = (↑(i+1:ℕ):ℝ)+u := by push_cast;linarith only [he]
  rw [hh,line_plus g (i+1) hu,←he,line_plus g i hu]
  by_cases hz : u = 0
  · rw [hz,mix_zero,mix_zero,add_zero,line_plus f i ht]
    exact mix_mono ht (h.le _) (h.le _)
  have hd : stop=0 ∨ i+1 < stop := by
    rcases hc with hv|hv
    · exact Or.inl hv
    right
    have hp := lt_of_le_of_ne hu.1 (Ne.symm hz)
    have h₁ : (i:ℝ)+1 < stop := by linarith only [hp,he,hv]
    exact_mod_cast h₁
  rcases le_total (u+t) 1 with hs|hs
  · rw [add_assoc (i:ℝ) u t,line_plus _ i (show u+t ∈ Icc 0 1 from ⟨add_nonneg hu.1 ht.1,hs⟩)]
    exact early h i hd hu ht hs
  rw [show (i:ℝ)+u+t=(↑(i+1:ℕ):ℝ)+(u+t-1) by push_cast;ring,
    line_plus _ _ (show u+t-1 ∈ Icc 0 1 from
      ⟨sub_nonneg.mpr hs,by linarith only [hu.2,ht.2]⟩)]
  exact late h i hd hu ht hs

lemma Below.shift (h : Below g f) (ha : 0 ≤ a) (ht : t ∈ Icc 0 1) :
    mix t (line g a) (line g (a+1)) ≤ line f (a+t) := h.shiftTo ha (Or.inl rfl) ht

lemma Below.back (h : Below g f stop) (hf : f 1 ≤ f 0) (a : ℝ)
    (hc : stop=0 ∨ a+1 ≤ stop) (ht : t ∈ Icc 0 1) :
    mix t (line g a) (line g (a+1)) ≤ line f (a+t) := by
  rcases le_total 0 a with ha|ha
  · exact h.shiftTo ha hc ht
  rw [line_off g ha]
  rcases le_total (a+1) 0 with h₁|h₁
  · rw [line_off g h₁,mix_self,line_off f (by linarith only [h₁,ht.2] : a+t ≤ 0)]
    exact h.le _
  have h₂ : a+1 ∈ Icc (0:ℝ) 1 := ⟨h₁,by linarith⟩
  have he (d : ℕ → ℝ) (v : ℝ) (hv : v ∈ Icc 0 1) :
      line d v = mix v (d 0) (d 1) := by simpa using line_plus d 0 hv
  rw [he g _ h₂]
  refine (mix_mono ht (h.le 0) (mix_mono h₂ (h.le 0) (h.le 1))).trans ?_
  rcases le_total (a+t) 0 with h₀|h₀
  · rw [line_off f h₀]
    exact mix_le ht le_rfl (mix_le h₂ le_rfl hf)
  rw [he f _ ⟨h₀,by linarith only [ha,ht.2]⟩]
  have hw : a+t ≤ t*(a+1) := by linarith only [mul_nonpos_of_nonpos_of_nonneg ha (weights ht).2]
  unfold mix
  linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hf)]

lemma Below.interpolate (h : Below g f stop) (x : ℝ) : line g x ≤ line f x :=
  line_mono h.le x

end
end XorOpenProblems.PriceTable
