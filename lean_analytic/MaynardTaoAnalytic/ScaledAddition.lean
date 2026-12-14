module

public import MaynardTaoAnalytic.UnitShare

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An increment at a vertical sample point. The price uses a single
fixed threshold R for every dimension and every prefix of the list. -/
variable {N h : ℕ} {v : Fin h → ℝ} {a L ε δ R t : ℝ}

def price (R t : ℝ) := exp sieveConstant*exp (-R/t)

lemma gain_snoc (N : ℕ) (v : Fin h → ℝ) (L a t : ℝ) :
    gain N L (Fin.snoc v t) a=gain N L v a+
      scale N L a*addGain N (tail N L v a) (t/scale N L a) := by
  have hh : tail N L (Fin.snoc v t) a=Fin.snoc (tail N L v a) (t/scale N L a) := by
    funext i;refine Fin.lastCases ?_ ?_ i <;> simp [tail]
  rw [gain,hh,gain,addGain,extra,extra];ring

lemma full_price (hn : 1 ≤ N) (hv : ∀ i,0<v i)
    (hs : 0 < scale N L a) (ht : 0 < t)
    (hr : scale N L a*value N L v a ≤ R) :
    (N:ℝ)*price R t ≤ qThresh (value N L v a) (t/scale N L a) := by
  have ht' := div_pos ht hs
  have hlo : log N+sieveConstant ≤ value N L v a :=
    (sieveConstant_spec.2.2 N hn).trans (prefix_Mk_le (fun i => (tail_pos hv hs i).le))
  have hq := div_le_div_of_nonneg_right (neg_le_neg hr) ht.le
  rw [price,qThresh,ite_eq_left ht',inv_div]
  conv_lhs => lhs;rw [← exp_log (by positivity : 0 < (N:ℝ))]
  rw [← exp_add,← exp_add,exp_le_exp]
  simp only [div_eq_mul_inv] at *
  linarith only [hlo,hq]

lemma charge_addition (hn : 2 ≤ N) (hl : 2 ≤ L) (hv : ∀ i,0<v i)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hd : δ ≤ ε) (hd' : 0 < δ) (hu : Uniform ε δ)
    (hm : L ≤ Mk_val (N-1)) (hp : 1/L ≤ δ)
    (ha : 1 ≤ a) (hg : gain N L v a ≤ ε/4) (hx : tax N L v a ≤ L*(ε/4))
    (hs : 1-ε ≤ scale N L a) (hr : scale N L a*value N L v a ≤ R)
    (hr' : R ≤ 2*L) (ht : 0 < t) :
    δ*gain N L v a+δ*((1-4*ε)*price R t) ≤
      δ*gain N L (Fin.snoc v t) a+(4*L*price R t)*defect N L v a := by
  have hn' : 1 ≤ N := by omega
  have hs' : 0 < scale N L a := by linarith
  have hl' : 0 < L := by linarith
  have hv' : value N L v a ≤ 4*L := by
    apply le_of_mul_le_mul_left _ hs'
    linarith only [hr,hr',mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤ scale N L a) hl'.le]
  have hq : 0 < price R t := by unfold price;positivity
  have h₁ := defect_nn hn hv hs'
  have hb := tail_pos hv hs'
  have hb' := div_pos ht hs'
  have h₀ := addGain_nonneg N hb hb'
  rw [gain_snoc]
  by_cases hc : 4*L*defect N L v a ≤ δ
  · have hi := good_unit hn hl hv he he' hd hu hm hp ha hg hx hv' hc _ hb'
    have hu' := mul_le_mul_of_nonneg_left (full_price hn' hv hs' ht hr)
      (by linarith : 0 ≤ 1-3*ε)
    have hz : (1-3*ε)*price R t ≤ addGain N (tail N L v a) (t/scale N L a) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
      linarith only [hi,hu']
    have hk := mul_le_mul hs hz
      (mul_nonneg (by linarith : 0 ≤ 1-3*ε) hq.le) hs'.le
    linarith only [mul_le_mul_of_nonneg_left hk hd'.le,
      mul_nonneg (by positivity : 0 ≤ δ*ε^2) hq.le,
      mul_nonneg (by positivity : 0 ≤ 4*L*price R t) h₁]
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hc) hq.le,
    mul_nonneg (by positivity : 0 ≤ δ*scale N L a) h₀,
    mul_nonneg (by positivity : 0 ≤ δ*ε) hq.le]

end
end MaynardTaoAnalytic.Relative.Adapt

