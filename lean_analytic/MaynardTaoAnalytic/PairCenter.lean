module

public import MaynardTaoAnalytic.InteractionError

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Centering subtracts a rank-two expression which makes no
contribution on one scalar constraint. -/
open Set Relative

def cancel (f : Unary) := ∫ t in Icc (0:ℝ) 1,centerWeight t*f t

variable {f : Unary} {K J : Binary}

lemma pairing_reg (hr : R2 K) (hf : R1 f) : R2 (fun x y => K x y*f x*f y) :=
  fun hx hy => ((hr hx hy).mul (hf hx)).mul (hf hy)

lemma pairing_sub (hr : R2 K) (hj : R2 J) (hf : R1 f) :
    pairing (fun s t => K s t-J s t) f = pairing K f-pairing J f := by
  unfold pairing
  simp_rw [sub_mul]
  exact sheet_sub (f:=fun s t => K s t*f s*f t) (g:=fun s t => J s t*f s*f t)
    (pairing_reg hr hf) (pairing_reg hj hf)

lemma pairing_center (hr : R2 K) (hf : R1 f) (hc : cancel f=0) :
    pairing (centered K) f=pairing K f := by
  let m := fun x => centerWeight x*f x
  let a := fun x => K x 0*f x
  let b := fun x => (K x 0-centerWeight x*K 0 0)*f x
  have hm : R1 m := fun hx => (center_reg hx).mul (hf hx)
  have ha : R1 a := fun hx => (hr hx (BFn.const _)).mul (hf hx)
  have hb : R1 b := fun hx => ((hr hx (BFn.const _)).sub
    ((center_reg hx).mul (BFn.const _))).mul (hf hx)
  have h₁ : R2 (fun s t => a s*m t) := fun hs ht => (ha hs).mul (hm ht)
  have h₂ : R2 (fun s t => m s*b t) := fun hs ht => (hm hs).mul (hb ht)
  have h₀ : R2 (fun s t => K s t*f s*f t) := pairing_reg hr hf
  have h₃ : R2 (fun s t => K s t*f s*f t - a s*m t) := fun hs ht => (h₀ hs ht).sub (h₁ hs ht)
  have he : (fun s t => centered K s t*f s*f t) =
      fun s t => K s t*f s*f t - a s*m t - m s*b t := by
    funext s t;unfold a b m centered;ring
  change (∫ x in Icc (0:ℝ) 1,m x) = 0 at hc
  rw [pairing,he,sheet_sub h₃ h₂,sheet_sub h₀ h₁,product_sheet,product_sheet,hc]
  simp only [zero_mul,mul_zero,sub_zero,pairing]

lemma Profile.pair_comparison {q : Binary} (hq : Profile q) (hf : R1 f) (hc : cancel f=0) :
    |pairing (kernel (Mk_val 3) q) f-pairing (kernel target small) f| ≤ 2/100*work f := by
  have hr : R2 (variation q) :=
    fun hx hy => (kernel_reg hq.reg _ hx hy).sub (kernel_reg small_reg _ hx hy)
  have hh := hq.var_pair hf
  rw [pairing_center hr hf hc] at hh
  unfold variation at hh
  rw [pairing_sub (K:=kernel (Mk_val 3) q) (J:=kernel target small)
    (kernel_reg hq.reg _) (kernel_reg small_reg _) hf] at hh
  exact hh

end
end MaynardTaoAnalytic.Quartic

