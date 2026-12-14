module

public import MaynardTaoAnalytic.WeakPerturbation

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Summing the predicted and the true energy over a constant weak
class. The bound on the true share is uniform in the maximizing vector. -/
open Finset Topology
variable {n h : ℕ} {b q T k : ℝ}

def weights (n h : ℕ) (b : ℝ) :=
  Fin.append (fun _ : Fin n => (1:ℝ)) (fun _ : Fin (h+1) => b)

def predicted (n h : ℕ) (b T : ℝ) :=
  ∑ i : Fin (h+1),Rates.target (weights n h b) T (Fin.natAdd (m:=h+1) n i)

def actual (b : ℝ) (F : L2Simplex (n+h+1)) :=
  (∑ i : Fin (h+1),b * J_func (Fin.natAdd (m:=h+1) n i) F) / twoClassM b n (h+1)

lemma weak_split (n h : ℕ) (f : Fin (n+h+1) → ℝ) :
    ∑ i,f i = (∑ i : Fin n,f (Fin.castAdd (h+1) i)) +
      ∑ i : Fin (h+1),f (Fin.natAdd (m:=h+1) n i) :=
  Fin.sum_univ_add (a:=n) (b:=h+1) f

lemma weak_root (hq : (n:ℝ)*exp (-T)+q = exp (-sieveConstant))
    (hb : (↑(h+1:ℕ):ℝ)*exp (-T/b) = q) :
    Rates.root (weights n h b) T := by
  change sumAt T (Append.list n (fun _ : Fin (h+1) => b)) = _
  rw [mass_split,sumAt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb]
  exact hq

lemma predicted_eq (hb : 0 < b) (hm : (↑(h+1:ℕ):ℝ)*exp (-T/b) = q) (n : ℕ) :
    predicted n h b T = q/(n*exp (-T)*b+q) := by
  let v := weights n h b
  let z := fun i => exp (sieveConstant-T/v i)/v i
  have he : (∑ i,z i) = exp sieveConstant*((n:ℝ)*exp (-T)+q/b) := by
    rw [Fin.sum_univ_add (a:=n) (b:=h+1)]
    simp only [z,v,weights,Fin.append_left,Fin.append_right,div_one,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,exp_sub,← hm,neg_div,exp_neg]
    ring
  have hu : (∑ i : Fin (h+1),z (Fin.natAdd (m:=h+1) n i)) = exp sieveConstant * (q/b) := by
    simp only [z,v,weights,Fin.append_right,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,exp_sub,← hm,neg_div,exp_neg]
    ring
  change (∑ i : Fin (h+1),z (Fin.natAdd (m:=h+1) n i)/(∑ j,z j)) = _
  rw [← sum_div,he,hu,mul_div_mul_left _ _ (exp_pos _).ne',
    show (n:ℝ)*exp (-T)+q/b = (n*exp (-T)*b+q)/b by field_simp]
  exact div_div_div_cancel_right₀ hb.ne' _ _

lemma actual_bound (hk : 1 < k) (F : L2Simplex (n+h+1))
    (hF : ‖F‖ = 1) (he : ⟪F,A_u (weights n h b) F⟫ = twoClassM b n (h+1))
    (hb : 0 < b) (hm : 0 < Mk_val n) :
    actual (n:=n) (h:=h) b F ≤ (twoClassM (k*b) n (h+1)-Mk_val n)/((k-1)*Mk_val n) := by
  let X := ∑ i : Fin (h+1),b * J_func (Fin.natAdd (m:=h+1) n i) F
  have hp : 0 ≤ X := sum_nonneg fun i _ =>
    mul_nonneg hb.le (integral_nonneg fun _ => sq_nonneg _)
  have hx := inner_A_u_le_M_var (weights n h (k*b)) F
  rw [inner_A_u_self,weak_split n h,hF,one_pow,mul_one] at hx
  rw [inner_A_u_self,weak_split n h] at he
  simp only [weights,Fin.append_left,Fin.append_right,one_mul] at hx he
  have h₁ := class_core_le n (h+1) hb
  have ht : (k-1)*X ≤ twoClassM (k*b) n (h+1)-Mk_val n := by
    unfold X
    rw [sub_mul,one_mul,mul_sum]
    simp only [← mul_assoc]
    unfold twoClassM M_var_any at *
    linarith
  exact (div_le_div_of_nonneg_left hp hm h₁).trans ((div_le_div_of_nonneg_right
    ((le_div_iff₀ (sub_pos.mpr hk)).mpr ((mul_comm _ _).le.trans ht)) hm.le).trans_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring))

lemma actual_nonneg (hb : 0 < b) (F : L2Simplex (n+h+1)) :
    0 ≤ actual (n:=n) (h:=h) b F := by
  exact div_nonneg (sum_nonneg fun i _ => mul_nonneg hb.le (integral_nonneg fun _ => sq_nonneg _))
    ((Mk_val_nonneg _).trans (class_core_le _ _ hb))

end
end MaynardTaoAnalytic.Relative

