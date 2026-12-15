module

public import MeshHat

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reproduction identities for the shifted tent functions. -/
variable {x t : ℝ} {i j k : ℕ}

lemma hats_before (f : ℕ → ℝ) (hx : 0 ≤ x) (hy : x ≤ i) :
    (∑ k ∈ Finset.range (i+1),hat k x * f (i-k)) = line f (i-x) := by
  by_cases hi : i=0
  · subst i
    have he : x=0 := by push_cast at hy;linarith
    simp [he,hat,line_off _ le_rfl]
  obtain ⟨k,hk,h⟩ := split_axis hx hy (Nat.pos_of_ne_zero hi)
  rw [two_hats (fun k => f (i-k)) h hk]
  let m := i-(k+1)
  have hm : (m:ℝ)+1+k=i := by
    exact_mod_cast (show m+1+k=i by unfold m;omega)
  have ht : 1-(x-k) ∈ Icc (0:ℝ) 1 := ⟨by linarith only [h.2],by linarith only [h.1]⟩
  rw [show (i:ℝ)-x = (m:ℝ)+(1-(x-k)) by linarith only [hm],line_plus _ _ ht,
    show i-k=m+1 by unfold m;omega]
  change mix (x-k) (f (m+1)) (f m) = _
  unfold mix;ring

lemma hats_after (f : ℕ → ℝ) (hf : ∀ j,400 ≤ j → f j=f 400) (j : ℕ) (hx : 0 ≤ x) :
    (∑ l ∈ Finset.range 401,flatHat l x * f (j+l)) = line f (j+x) := by
  rcases le_total x 400 with h|h
  · obtain ⟨k,hk,h₁⟩ := split_axis hx (by simpa using h : x ≤ (↑(400:ℕ):ℝ)) (by decide)
    simp only [flat_same _ h]
    rw [two_hats (fun k => f (j+k)) h₁ hk,
      show (j:ℝ)+x=(↑(j+k:ℕ):ℝ)+(x-k) by push_cast;ring,
      line_plus _ _ (show x-k ∈ Icc (0:ℝ) 1 from
        ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩),Nat.add_assoc]
  rw [line_cap hf (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]),
      Finset.sum_eq_single_of_mem 400 (by decide)]
  · rw [flatHat,ite_eq_left rfl,min_eq_left (le_trans (by linarith : 1 ≤ x+1-400)
      (le_max_right _ _)),one_mul,hf _ (by omega)]
  intro r hr hne
  rw [Finset.mem_range] at hr
  have he : (↑(r+1:ℕ):ℝ) ≤ 400 := by exact_mod_cast (show r+1≤400 by omega)
  push_cast at he
  rw [flatHat,ite_eq_right hne,hat_high (he.trans h),zero_mul]

lemma Jensen_line {f : ℕ → ℝ} (hf : ∀ i,f i ∈ Icc (-(3/10)) 10) (ht : t ∈ Icc 0 2)
    (x : ℝ) : line (fun i => 1+F t (f i)) x ≤ 1+F t (line f x) := by
  rw [line,line,←mix_add,mix_self]
  exact add_le_add_right (F_concave ht (frac_mem _) (hf _) (hf _)) _

def toGrid (c : Tab) (t : ℝ) : Tab := fun i j => 1+F t (c i j)

lemma Jensen {c : Tab} (hc : box c) (ht : t ∈ Icc 0 2)
    (x y : ℝ) :
    line (fun i => line (toGrid c t i) y) x ≤
      1+F t (line (fun i => line (c i) y) x) := by
  refine le_trans ?_ (Jensen_line (fun i => line_range (hc i) y) ht x)
  exact line_mono (fun i => Jensen_line (hc i) ht y) _

end
end XorOpenProblems.PriceTable
