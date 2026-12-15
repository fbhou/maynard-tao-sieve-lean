module

public import KySeed

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The symmetric insertion is a sum of d+1 elementary insertions.
There are d(d+1) ordered pairs of distinct positions. -/

variable {n : ℕ} {B : ℝ}
def last (n : ℕ) := Fin.last (n+3)
def penult (n : ℕ) : Fin (n+4) := (Fin.last (n+2)).castSucc

lemma different (n : ℕ) : penult n ≠ last n := Fin.castSucc_ne_last _

lemma send_positions (i j : Fin (n+4)) (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n+4)),σ i = last n ∧ σ j = penult n := by
  let e := Equiv.swap i (last n)
  have he : e i = last n := Equiv.swap_apply_left _ _
  have hj : last n ≠ e j := he ▸ e.injective.ne h
  refine ⟨e.trans (Equiv.swap (e j) (penult n)),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,he]
  exact Equiv.swap_apply_of_ne_of_ne hj (different n).symm

def normer (n : ℕ) := (√(dim n*(↑(n+4:ℕ):ℝ)))⁻¹

def larger (B : ℝ) (u : Wave n) :=
  normer n • ∑ i,atPos B u i

lemma weighted_count (F : Fin (n+4) → Fin (n+4) → ℝ) (a b : ℝ)
    (ha : ∀ i,F i i=a) (hb : ∀ i j,i ≠ j → F i j=b) :
    normer n^2 * (∑ i,∑ j,F i j) = a/dim n + b := by
  have he (i : Fin (n+4)) : (∑ j,F i j) = a+dim n*b := by
    rw [Fin.sum_univ_succAbove _ i,ha]
    simp only [fun j => hb i _ (i.succAbove_ne j).symm,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,dim]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hx := dim_pos n
  rw [normer,inv_pow,sq_sqrt (by positivity)]
  field_simp

lemma count_pair (s : Large B n) (u v : Wave n)
    (P : L2Simplex (n+4) → L2Simplex (n+4) → ℝ)
    (hp : ∀ σ a b,P (permL2 σ a) (permL2 σ b) = P a b) :
    normer n^2*(∑ i,∑ j,P (atPos B u i) (atPos B v j)) =
    P (atPos B u (last n)) (atPos B v (last n))/dim n +
    P (atPos B u (last n)) (atPos B v (penult n)) := by
  have h (σ : Equiv.Perm (Fin (n+4))) (i j : Fin (n+4)) :
      P (atPos B u i) (atPos B v j) = P (atPos B u (σ i)) (atPos B v (σ j)) := by
    rw [←hp σ (atPos B u i) (atPos B v j),axis_perm s,axis_perm s]
  apply weighted_count
  · intro i
    simpa only [Equiv.swap_apply_left] using h (Equiv.swap i (last n)) i i
  intro i j hij
  obtain ⟨σ,h₁,h₂⟩ := send_positions i j hij
  simpa only [h₁,h₂] using h σ i j

lemma larger_pair (s : Large B n) (u v : Wave n) :
    ⟪larger B u,larger B v⟫ =
      ⟪atPos B u (last n),atPos B v (last n)⟫/dim n+
      ⟪atPos B u (last n),atPos B v (penult n)⟫ := by
  rw [larger,larger,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq]
  simp_rw [sum_inner,inner_sum]
  exact count_pair s u v (fun x y => ⟪x,y⟫) permL2_inner

lemma larger_energy (s : Large B n) (u v : Wave n) (T : ℝ) :
    formVal T (larger B u) (larger B v) =
      formVal T (atPos B u (last n)) (atPos B v (last n))/dim n+
      formVal T (atPos B u (last n)) (atPos B v (penult n)) := by
  have he (σ : Equiv.Perm (Fin (n+4))) (x y : L2Simplex (n+4)) :
      formVal T (permL2 σ x) (permL2 σ y) = formVal T x y := by
    rw [formVal,formVal,A_u_permL2,permL2_inner,permL2_inner];rfl
  rw [←count_pair s u v (formVal T) he]
  simp only [formVal,larger,map_smul,map_sum,real_inner_smul_left,real_inner_smul_right,
    sum_inner]
  simp only [inner_sum,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

end
end XorOpenProblems.Ky
