module

public import MaynardTaoAnalytic.ProductDistance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniformity over the coordinate index and consequences for the
quantile distribution of a positive maximizing vector. -/
open Topology Set

def productLoss (n : ℕ) := 2*(1-((n:ℝ)+2)*adjacentIncrement n*(Mk_val (n+1)/Mk_val (n+2)))

theorem productLoss_limit : Tendsto productLoss atTop (𝓝 0) := by
  have hz : Tendsto adjacentIncrement atTop (𝓝 0) := by
    have h := pointwise_increment.div_atTop (tendsto_atTop_add_const_right _ (2:ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact h.congr fun n => mul_div_cancel_left₀ _ (by positivity)
  have ht : Tendsto (fun n => Mk_val (n+2)) atTop atTop := by
    have hl := tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
    refine (hl.atTop_add (sieveConstant_spec.2.1.comp (tendsto_add_atTop_nat 2))).congr fun n => ?_
    simp only [Function.comp_apply];ring
  have hr : Tendsto (fun n => Mk_val (n+1)/Mk_val (n+2)) atTop (𝓝 1) := by
    have h := (hz.div_atTop ht).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hp : 0 < Mk_val (n+2) := (M_var_nonneg _).trans_lt
      (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))
    unfold adjacentIncrement;field_simp;ring
  have h := ((pointwise_increment.mul hr).const_sub 1).const_mul 2
  rw [mul_one,sub_self,mul_zero] at h
  exact h

variable {n : ℕ}

def scale (n : ℕ) := ((n+2:ℕ):ℝ) * Mk_val (n+2)

def Maximizing (f : L2Simplex (n+2)) : Prop :=
  ‖f‖ = 1 ∧ (0 ≤ᵐ[μSimplex (n+2)] (f : Vec (n+2) → ℝ)) ∧
    A_u (fun _ => 1) f = Mk_val (n+2) • f

lemma Maximizing.symm {f : L2Simplex (n+2)} (hf : Maximizing f) (σ : Equiv.Perm (Fin (n+2))) :
    permL2 σ f = f := by
  exact maximizer_perm_invariant (fun _ => zero_lt_one) rfl
    (norm_ne_zero_iff.mp (by rw [hf.1];norm_num)) hf.2.1 hf.2.2

def factorized (f : L2Simplex (n+2)) (i : Fin (n+2)) :=
  productTrial ((n+2:ℕ):ℝ) (Mk_val (n+2)) i f

theorem maximizing_product {f : L2Simplex (n+2)} (hf : Maximizing f) (i : Fin (n+2)) :
    (∫ x, (onSimplex (n+2) f x - factorized f i x)^2) ≤ productLoss n := by
  have hn : 0 < ((n+2:ℕ):ℝ) := by positivity
  have hd := (le_div_iff₀ hn).mp (Mk_val_increment_le_inv (n+1))
  rw [mul_comm] at hd
  have h := product_distance rfl (M_var_nonneg _) (Mk_val_strict_mono
    (Nat.lt_succ_self (n+1))) hd hf.2.2 rfl hf.1 hf.symm hf.2.1 i
  rw [Nat.cast_add,Nat.cast_ofNat] at h
  unfold factorized;rw [Nat.cast_add,Nat.cast_ofNat]
  exact h

theorem maximizing_product_limit (F : ∀ n, L2Simplex (n+2))
    (hf : ∀ n, Maximizing (F n)) (i : ∀ n, Fin (n+2)) :
    Tendsto (fun n => ∫ x, (onSimplex (n+2) (F n) x - factorized (F n) (i n) x)^2)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => maximizing_product (hf n) (i n)) productLoss_limit

lemma scale_pos (n : ℕ) : 0 < scale n :=
  mul_pos (by positivity) ((M_var_nonneg _).trans_lt
    (Mk_val_strict_mono (Nat.lt_succ_self (n+1))))

lemma top_norm {f : L2Simplex (n+2)} (hf : Maximizing f) :
    (∫ x, (onSimplex (n+2) f x)^2) = 1 := by
  change I_func _ f = 1
  rw [L2Simplex.I_func_eq_norm_sq,hf.1,one_pow]

lemma factor_norm {f : L2Simplex (n+2)} (hf : Maximizing f) (i : Fin (n+2)) :
    Integrable (fun x => factorized f i x ^ 2) volume ∧ (∫ x, factorized f i x ^ 2) = 1 :=
  product_sq i f (by positivity)
    ((M_var_nonneg _).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self (n+1))))
    (symmetric_energy hf.2.2 hf.1 hf.symm i)

lemma distance_int {f : L2Simplex (n+2)} (hf : Maximizing f) (i : Fin (n+2)) :
    Integrable (fun x => (onSimplex (n+2) f x - factorized f i x)^2) volume := by
  have h₁ := L2Simplex.integrable_sq_onSimplex f
  have h₂ := (factor_norm hf i).1
  have h₃ : Integrable (fun x => onSimplex (n+2) f x * factorized f i x) volume :=
    prod_mix (by positivity) ((M_var_nonneg _).trans_lt
      (Mk_val_strict_mono (Nat.lt_succ_self (n+1)))) i f
  convert (h₁.add h₂).sub (h₃.const_mul 2) using 1
  ext x;simp only [Pi.add_apply,Pi.sub_apply];ring

end
end MaynardTaoAnalytic.Fock
