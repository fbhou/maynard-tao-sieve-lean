module

public import MaynardTaoAnalytic.PrefixAverage

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The same averaging interval works for all prefixes of a fixed
list. We sum the bounds before returning to the original dimension. -/
open Finset
variable {n r k h : ℕ} {b : Fin h → ℝ} {ε δ H x V q U : ℝ}

structure WindowData (n k : ℕ) (ε δ H x V q U : ℝ) : Prop where
  base : RegularBase n k
  acc : Accurate ε δ
  eps : 0 < ε
  eps' : ε ≤ 1/8
  delta : 0 < δ
  bound : 2 ≤ H
  prev : 1 ≤ n-1
  high : 2*H ≤ Mk_val (n-1)
  prec : 1/Mk_val (n-1) ≤ δ
  small : U ≤ 1
  shift : 54*H*q + (k:ℝ)/n ≤ V
  height : Mk_val n+V ≤ x
  xpos : 0 ≤ x
  rare : x*(2*(((k:ℝ)+1)*drift n k)+(n:ℝ)*(108*H*U)) ≤ ε*δ*((k:ℝ)+1)
  move : V*U ≤ ε*q
  back : rho n*((k:ℝ)/n) ≤ ε*q

lemma WindowData.step (hw : WindowData n k ε δ H x V q U)
    (hb : ∀ i,0 < b i) (hb' : ∀ i,b i ≤ H)
    (hQ : Q n b ≤ q) (hU : sumAt (Mk_val n-1) b ≤ U) {t : ℝ} (ht : 0 < t) :
    ((k:ℝ)+1)*((1-4*ε)*prospective n V t) ≤
      ∑ i ∈ range (k+1),addGain (n+i) b t := by
  have hn : n = n-1+1 := by have := hw.prev;omega
  have hH := hw.bound
  have hM := hw.high
  have hh := hw.small
  have hu : Q n b ≤ U := (sumAt_mono hb (sub_le_self _ zero_le_one)).trans hU
  have hp : Q (n-1) b ≤ U := by
    have he := prev_threshold (n-1)
    rw [← hn] at he
    exact (sumAt_mono hb he).trans hU
  have hz : 1 ≤ n := hw.base.1
  have hx := extra_le hz (by linarith : 1 ≤ H)
    (hM.trans (Mk_val_mono (Nat.sub_le n 1))) hb hb' (by linarith)
  have hy := extra_le hw.prev (by linarith : 1 ≤ H) hM hb hb' (by linarith)
  have ht0 : 0 ≤ 54*H := by linarith
  refine lower_average hw.acc hw.eps hw.eps' hw.delta hw.base hn (by linarith)
    hw.prec hb ht ?_ hw.height hw.xpos ?_ hw.rare
  · exact (add_le_add (hx.trans (mul_le_mul_of_nonneg_left hQ ht0)) le_rfl).trans hw.shift
  · linarith only [hx,hy,mul_le_mul_of_nonneg_left hu ht0,mul_le_mul_of_nonneg_left hp ht0]

theorem WindowData.list (hw : WindowData n k ε δ H x V q U)
    (hb : ∀ i,0 < b i) (hb' : ∀ i,b i ≤ H)
    (hQ : Q n b ≤ q) (hU : sumAt (Mk_val n-1) b ≤ U) :
    ((k:ℝ)+1)*((1-4*ε)*(exp sieveConstant*sumAt (Mk_val n+V) b)) ≤
      ∑ i ∈ range (k+1),extra (n+i) b := by
  induction h with
  | zero =>
    have he : b = fun _ => 0 := funext fun i => i.elim0
    rw [he];simp [extra,Append.total,Append.list,M_var_any_append_zero (fun _ => zero_le_one),
      M_var_any_ones,sumAt]
  | succ h ih =>
    let v := fun i : Fin h => b i.castSucc
    let t := b (Fin.last h)
    have hv : ∀ i,0 < v i := fun i => hb _
    have hvH : ∀ i,v i ≤ H := fun i => hb' _
    have ht : 0 < t := hb _
    have he : b = Fin.snoc v t := by ext i;refine Fin.lastCases ?_ ?_ i <;> simp [v,t]
    have hs (s : ℝ) : sumAt s b = sumAt s v + exp (-s/t) := by
      rw [he,sumAt,Fin.sum_univ_castSucc];simp [sumAt]
    have hu' : sumAt (Mk_val n-1) v ≤ U :=
      (le_add_of_nonneg_right (exp_pos _).le).trans ((hs _).symm.le.trans hU)
    have hq' : Q n v ≤ q :=
      (le_add_of_nonneg_right (exp_pos _).le).trans ((hs _).symm.le.trans hQ)
    have h₁ := add_le_add (ih hv hvH hq' hu') (hw.step hv hvH hq' hu' ht)
    rw [← sum_add_distrib] at h₁
    have h₂ (i : ℕ) : extra (n+i) v + addGain (n+i) v t = extra (n+i) b := by
      rw [he];unfold extra addGain;ring
    simp_rw [h₂] at h₁
    rw [hs]
    unfold prospective at h₁
    exact le_trans (by apply le_of_eq;ring) h₁

theorem WindowData.lower (hw : WindowData n k ε δ H x V q U)
    (hb : ∀ i,0 < b i) (hb' : ∀ i,b i ≤ H)
    (hQ : Q n b = q) (hU : sumAt (Mk_val n-1) b ≤ U) :
    ((1-4*ε)*exp sieveConstant*(1-ε) - ε)*q ≤ extra n b := by
  have hpn := hw.base.1
  have hn : 0 < (n:ℝ) := by positivity
  have h₀ : 0 ≤ q := hQ ▸ Q_nonneg n b
  have h₁ := hw.shift
  have hH := hw.bound
  have hv : 0 ≤ V := le_trans (by positivity) h₁
  have hmove := (sum_move b hv (Mk_val n)).trans
    ((mul_le_mul_of_nonneg_left hU hv).trans hw.move)
  change Q n b - _ ≤ _ at hmove
  have hs : (1-ε)*q ≤ sumAt (Mk_val n+V) b := by linarith
  have hu : ∑ i ∈ range (k+1),extra (n+i) b ≤ ((k:ℝ)+1)*(extra n b + ε*q) := by
    refine (sum_le_sum (fun i hi => (hw.base.pull hb (Nat.le_of_lt_succ
      (mem_range.mp hi))).trans (add_le_add le_rfl hw.back))).trans_eq ?_
    simp [nsmul_eq_mul,mul_add]
  have h₃ := (hw.list hb hb' hQ.le hU).trans hu
  have h₄ := le_of_mul_le_mul_left h₃ (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (exp_pos sieveConstant).le)
    (by linarith [hw.eps'] : 0 ≤ 1-4*ε)
  linarith only [h₄,h₅]

end
end MaynardTaoAnalytic.Relative

