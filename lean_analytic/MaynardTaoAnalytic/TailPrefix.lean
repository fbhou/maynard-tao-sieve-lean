module

public import MaynardTaoAnalytic.TailUniform
public import MaynardTaoAnalytic.BoundedAppend

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A finite recursion for the error of the additive approximation.
The natural scaling of the deletion bounds is n+1. -/
open Finset
variable {n h : ℕ} {b : Fin h → ℝ}

def list (n : ℕ) (b : Fin h → ℝ) := Fin.append (fun _ : Fin n => (1:ℝ)) b
def total (n : ℕ) (b : Fin h → ℝ) := M_var_any (list n b)
def price (n : ℕ) (b : Fin h → ℝ) := ∑ i,qThresh (Mk_val n) (b i)
def gap (n : ℕ) (b : Fin h → ℝ) := price n b - ((n:ℝ)+1)*(total n b-Mk_val n)
def step (n : ℕ) (b : Fin h → ℝ) := total (n+1) b-total n b
def baseGap (n : ℕ) := 1-((n:ℝ)+1)*(Mk_val (n+1)-Mk_val n)
def cost (n h : ℕ) := ((h:ℝ)+1)/((n:ℝ)+1)

lemma price_bound (n : ℕ) (hb1 : ∀ i,b i ≤ 1) : price n b ≤ h := by
  refine (sum_le_sum (s:=univ) (fun i _ => qThresh_le_one (Mk_val_nonneg n) (hb1 i))).trans_eq ?_
  simp

lemma total_bound (n : ℕ) (hb : ∀ i,0 ≤ b i) (hb1 : ∀ i,b i ≤ 1) :
    0 ≤ total n b-Mk_val n ∧ total n b-Mk_val n ≤ h/((n:ℝ)+1) :=
  ⟨(appended_weights_le hb hb1).1,(appended_weights_le hb hb1).2.trans
    (div_le_div_of_nonneg_right (price_bound n hb1) (by positivity))⟩

lemma gap_nonneg (n : ℕ) (hb : ∀ i,0 ≤ b i) (hb1 : ∀ i,b i ≤ 1) : 0 ≤ gap n b := by
  rw [gap,sub_nonneg,mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (appended_weights_le hb hb1).2

lemma list_nonneg (n : ℕ) (hb : ∀ i,0 ≤ b i) : ∀ i,0 ≤ list n b i := by
  intro i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [list,hb]

lemma step_bound (n : ℕ) (hb : ∀ i,0 ≤ b i) :
    0 ≤ step n b ∧ step n b ≤ 1/((n:ℝ)+1) := by
  unfold step total list
  rw [← snoc_unit_prefix n hb]
  refine ⟨sub_nonneg.mpr ?_,prefix_unit_step hb⟩
  change M_var_any (list n b) ≤ M_var_any (Fin.snoc (list n b) 1)
  rw [← M_var_any_snoc_zero (list_nonneg n hb)]
  exact M_var_any_mono (Fin.lastCases (by simp)
    (fun i => by simpa [list] using list_nonneg n hb i))
    (Fin.lastCases (by simp) (fun i => by simp))

lemma price_loss (hm : 1 ≤ Mk_val n) (hb1 : ∀ i,b i ≤ 1) :
    price n b-price (n+1) b ≤ (h:ℝ)/((n:ℝ)+1) := by
  rw [price,price,← sum_sub_distrib]
  have hp := Mk_val_mono (Nat.le_succ n)
  have h₁ : (Mk_val (n+1)-Mk_val n)/Mk_val n ≤ 1/((n:ℝ)+1) := by
    refine (div_le_self (sub_nonneg.mpr hp) hm).trans ?_
    simpa using Mk_val_increment_le_inv n
  refine (sum_le_sum (fun i _ => (q_change (by linarith : 0 < Mk_val n) hp (hb1 i)).trans h₁)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma step_loss (hm : 1 ≤ Mk_val n) (hb : ∀ i,0 ≤ b i) (hb1 : ∀ i,b i ≤ 1) :
    1-(n:ℝ)*step n b ≤ baseGap n + gap (n+1) b + 2*cost n h := by
  have h₁ := price_loss hm hb1
  have h₂ := (step_bound n hb).2
  have h₃ := gap_nonneg n hb hb1
  have h₄ := (total_bound (n+1) hb hb1).2.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity : 0 < (n:ℝ)+1) (by push_cast;linarith))
  have h₅ : 0 ≤ 1/((n:ℝ)+1) := by positivity
  unfold baseGap cost gap step at *
  rw [add_div,Nat.cast_add,Nat.cast_one]
  linarith

lemma append_cost (hm : 1 ≤ Mk_val n) (hb : ∀ i,0 ≤ b i) (hb1 : ∀ i,b i ≤ 1)
    {t : ℝ} (ht : t ≤ 1) :
    qThresh (Mk_val n) t - qThresh (total n b) t ≤ (h:ℝ)/((n:ℝ)+1) := by
  obtain ⟨hp,hq⟩ := total_bound n hb hb1
  exact (q_change (by linarith) (sub_nonneg.mp hp) ht).trans ((div_le_self hp hm).trans hq)

lemma step_stability (hm : 1 ≤ Mk_val n) (hb : ∀ i,0 ≤ b i)
    {t ε : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    step n b * (qThresh (total n b) t - loss ε (total n b) (step n b) n) ≤
      total n (Fin.snoc b t) - total n b := by
  let S := (univ : Finset (Fin n)).map (Fin.castAddEmb h)
  have hS : ∀ i ∈ S,list n b i = 1 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact Fin.append_left _ _ _
  have h₁ : 0 < total n b := lt_of_lt_of_le (by linarith : 0 < Mk_val n) (prefix_Mk_le hb)
  have hz := stability (list_nonneg n hb) rfl h₁ (snoc_unit_prefix n hb).symm S hS ht ht1 hε hε1
  have he : S.card = n := by simp [S]
  rw [he] at hz
  unfold step total list
  rw [Fin.append_snoc]
  exact hz

end
end MaynardTaoAnalytic.Append

