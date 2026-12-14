module

public import MaynardTaoAnalytic.MeshPotential

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! One backward mass evaluation controls all scaled tails, even
at the extra vertical point used to estimate a supporting slope. -/
variable {h N : ℕ} {v : Fin h → ℝ} {H L U a t : ℝ}

structure Bounded (L H U : ℝ) (v : Fin h → ℝ) : Prop where
  pos : ∀ i,0<v i
  bound : ∀ i,v i ≤ H
  mass : sumAt (L-1) v ≤ U

def cap (H U : ℝ) := 432*H*U

lemma tail_mass (hn : 1 ≤ N) :
    Q N (tail N L v a) = sumAt (a*L) v := by
  unfold Q sumAt
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tail,div_div_eq_mul_div,neg_mul,mul_comm (Mk_val N),scale_eq hn]

lemma Bounded.coarse (hv : Bounded L H U v) (hH : 2 ≤ H) (hU : U ≤ 1)
    (hL : 8*H ≤ L) (hn : 1 ≤ N) (hlo : L ≤ Mk_val N) (hhi : Mk_val N ≤ 2*L)
    (ha : L-1 ≤ a*L) (ha' : a ≤ 2) :
    gain N L v a ≤ cap H U := by
  have hl : 2 ≤ L := by linarith
  have hp := norm_pos hn
  have he := scale_eq hn L a
  have hs : 1/4 ≤ scale N L a := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  have ht : scale N L a ≤ 2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he,hlo,mul_le_mul_of_nonneg_right ha' (show 0 ≤ L by linarith)]
  have hs' : 0 < scale N L a := by linarith
  have hv' : ∀ i,tail N L v a i ≤ 4*H := by
    intro i
    apply (div_le_iff₀ hs').mpr
    linarith only [hv.bound i,mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ H)]
  have hq : Q N (tail N L v a) ≤ U := by
    rw [tail_mass hn]
    exact (sumAt_mono hv.pos ha).trans hv.mass
  have hb := tail_pos hv.pos hs'
  have hu := extra_le hn (by linarith : 1 ≤ 4*H) (by linarith) hb hv' (by linarith)
  rw [gain]
  refine (mul_le_mul ht hu (extra_nonneg N hb) (by norm_num)).trans ?_
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ H by linarith)]

lemma Bounded.slope (hv : Bounded L H U v) (hH : 2 ≤ H) (hU : U ≤ 1)
    (hL : 8*H ≤ L) (hn : 2 ≤ N) (hlo : L ≤ Mk_val N) (hhi : Mk_val N ≤ 2*L)
    (ha : 1 ≤ a) (ha' : a ≤ 2) :
    tax N L v a ≤ L*cap H U := by
  have hl : 2 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hn' : 1 ≤ N := by omega
  have hv₀ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hl
  have hb : 0 < a-1/L := by linarith
  have h₁ : L-1 ≤ (a-1/L)*L := by
    rw [sub_mul,div_mul_cancel₀ _ hl'.ne']
    linarith only [mul_le_mul_of_nonneg_right ha hl'.le]
  have hu := hv.coarse hH hU hL hn' hlo hhi h₁ ((sub_le_self a (by positivity : 0 ≤ 1/L)).trans ha')
  have ha₀ := zero_lt_one.trans_le ha
  have hg := gain_nonneg hv.pos (scale_pos hn' hl' ha₀)
  have he := support hn hl' hv.pos ha₀ hb
  rw [sub_right_comm a (1/L) a,sub_self,zero_sub,neg_mul,sub_neg_eq_add] at he
  rw [mul_comm L,← div_le_iff₀ hl']
  linarith only [he,hu,hg,show 1/L*tax N L v a = tax N L v a/L by ring]

end
end MaynardTaoAnalytic.Relative.Adapt

