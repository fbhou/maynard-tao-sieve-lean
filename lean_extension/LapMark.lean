module

public import LapSector

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate after marking one position. The sum over all choices
cancels the extra factorial, leaving a finite binomial transform. -/
variable {a z : ℝ} {p n : ℕ}
open Finset

def markSum (a z : ℝ) (r p n : ℕ) := ∑ k ∈ range (p+1),
  (p.choose k:ℝ)*mu a z (r+2*k)*bucket a z (p-k) n

lemma mark_coord (ha : 0 < a) (hz : 0 < z)
    (h : ∀ k ≤ p, Integrable (vol (n:=n) a z k))
    (i : Fin (n+1)) (r : ℕ) :
    Evaluates (fun X : Vec (n+1) => vol a z p X*(X i)^r)
      ((↑(n+1:ℕ):ℝ)⁻¹ *markSum a z r p n) := by
  apply insert_val i
  let F := fun k (Y : ℝ × Vec n) => (p.choose k:ℝ)*
    ((atom a z Y.1*Y.1^(r+2*k))*vol a z (p-k) Y.2)
  have hh (k : ℕ) (_ : k ∈ range (p+1)) :
      Evaluates (F k) ((p.choose k:ℝ)*mu a z (r+2*k)*bucket a z (p-k) n) := by
    have hv : Evaluates (vol (n:=n) a z (p-k)) (bucket a z (p-k) n) :=
      Evaluates.refl (h _ (Nat.sub_le p k))
    rw [mul_assoc]
    exact ((atom_eval ha hz (r+2*k)).tensor hv).scale _
  refine ((Evaluates.fin _ hh).scale (↑(n+1:ℕ):ℝ)⁻¹).congr ?_ rfl
  intro Y
  rw [vol,density_at,feature_at,Fin.insertNth_apply_same,add_pow,Finset.mul_sum,
    Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  unfold F vol
  rw [pow_add,←pow_mul]
  ring

lemma mark_eval (ha : 0 < a) (hz : 0 < z)
    (h : ∀ k ≤ p, Integrable (vol (n:=n) a z k)) (r : ℕ) :
    Evaluates (fun X : Vec (n+1) => vol a z p X*feature r X)
      (markSum a z r p n) := by
  refine (Evaluates.fin univ (fun i _ => mark_coord ha hz h i r)).congr ?_ ?_
  · intro X;rw [feature,mul_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

lemma all_integrable (ha : 0 < a) (hz : 0 < z) (p n : ℕ) :
    Integrable (vol (n:=n) a z p) := by
  unfold vol
  induction p using Nat.strong_induction_on generalizing n with
  | ind p ih =>
    cases p with
    | zero =>
      simp only [pow_zero,mul_one]
      exact (density_eval ha hz n).int
    | succ p =>
      cases n with
      | zero =>
        simp only [feature,Finset.univ_eq_empty,Finset.sum_empty,zero_pow
          (Nat.succ_ne_zero _),mul_zero]
        exact integrable_zero _ _ _
      | succ n =>
        have h := mark_eval (n:=n) (p:=p) ha hz
          (fun k hk => ih k (Nat.lt_succ_of_le hk) n) 2
        simpa only [vol,pow_succ,mul_assoc] using h.int

lemma bucket_eval (ha : 0 < a) (hz : 0 < z) (p n : ℕ) :
    Evaluates (vol (n:=n) a z p) (bucket a z p n) :=
  Evaluates.refl (all_integrable ha hz p n)

lemma cost_eval (ha : 0 < a) (hz : 0 < z) (p n : ℕ) :
    Evaluates (fun X : Vec n => vol a z p X * feature 1 X) (cost a z p n) := by
  apply Evaluates.refl
  cases n with
  | zero =>
    simp only [feature,Finset.univ_eq_empty,Finset.sum_empty,mul_zero]
    exact integrable_zero _ _ _
  | succ n => exact (mark_eval ha hz (fun k _ => all_integrable ha hz k n) 1).int

lemma bucket_succ (ha : 0 < a) (hz : 0 < z) (p n : ℕ) :
    bucket a z (p+1) (n+1) = markSum a z 2 p n := by
  have h := mark_eval (n:=n) (p:=p) ha hz (fun k _ => all_integrable ha hz k n) 2
  simpa only [bucket,vol,pow_succ,mul_assoc] using h.eq

lemma cost_succ (ha : 0 < a) (hz : 0 < z) (p n : ℕ) :
    cost a z p (n+1) = markSum a z 1 p n :=
  (mark_eval ha hz (fun k _ => all_integrable ha hz k n) 1).eq

end
end XorOpenProblems.Laplace
