module

public import MaynardTaoAnalytic.SupportLine

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! At each dimension we retain a supporting line and the exact
deletion inequality for that same line. The coefficient J is the
contribution of one marked unit coordinate. -/
open Finset
open MaynardTaoAnalytic.Append (total)

def surplus (N J m T : ℝ) := N*J/T-N*(T-m)
structure Point (N J m T : ℝ) (scaled nextVal : ℝ → ℝ) : Prop where
  pos : 0 ≤ J
  support : ∀ z : ℝ,0 ≤ z → z*T+(1-z)*N*J ≤ scaled z
  charge : 0 ≤ surplus N J m T
  lower : ∀ {ε δ : ℝ},Uniform ε δ → Step ε δ N J m T nextVal

variable {N : ℕ} {h : ℕ} {v : Fin h → ℝ}

lemma point_of_mark {k : ℕ} (a p : Fin k → ℝ) (w : ℝ → Fin k → ℝ)
    {m T n : ℝ} (scaled nextVal : ℝ → ℝ)
    (ha : ∀ i,0<a i) (hp : ∀ i,p i=0 ∨ a i=1)
    (hw : ∀ z : ℝ,∀ i,w z i=z*a i+(1-z)*p i)
    (hn : 1 ≤ n) (hc : n=(∑ i,p i)+1)
    (hm : m=M_var_any a) (hm1 : 1 ≤ m)
    (ht : T=M_var_any (Fin.snoc a 1))
    (hs : ∀ z : ℝ,0 ≤ z → M_var_any (Fin.snoc (w z) 1) = scaled z)
    (h₀ : scaled 0 ≤ T)
    (hg : ∀ b : ℝ,0 < b →
       M_var_any (Fin.snoc (Fin.snoc a 1) b)-T = nextVal b) :
    ∃ J,Point n J m T scaled nextVal := by
  cases k with
  | zero => rw [hm] at hm1;change (1:ℝ) ≤ 0 at hm1;norm_num at hm1
  | succ k =>
    let J := lastJ ha zero_lt_one
    have hpos : 0 ≤ J := by
      apply le_trans _ (lastJ_lower ha zero_lt_one)
      exact mul_nonneg (M_var_nonneg _) (inc_pos ha zero_lt_one).le
    have hs' (z : ℝ) (hz : 0 ≤ z) : z*T+(1-z)*n*J ≤ scaled z := by
      rw [← hs z hz,ht]
      exact mark_affine ha hc hp (hw z)
    have hv : n*lastJ ha zero_lt_one ≤ M_var (Fin.snoc a 1) := by
      have hh := (hs' 0 le_rfl).trans h₀
      rw [ht] at hh
      simp only [zero_mul,sub_zero,one_mul,zero_add] at hh
      exact hh
    have hb := step_cap ha hn hv
    refine ⟨J,hpos,hs',?_,?_⟩
    · rw [hm,ht];exact hb.2
    intro ε δ hu hm' hp' hne hsur b hb'
    rw [← hg b hb']
    rw [ht,hm] at hne hsur
    rw [hm] at hm' hp'
    rw [ht]
    exact hu ha hn hb.1 hm' hp' hne hsur b hb'

def vary (z : ℝ) (v : Fin h → ℝ) := fun i => z*v i

lemma total_zero (N : ℕ) (v : Fin h → ℝ) : total N (vary 0 v) = Mk_val N := by
  have h : vary 0 v=(fun _ => (0:ℝ)) := by funext;simp [vary]
  rw [h,total,Append.list,M_var_any_append_zero (fun _ => zero_le_one),M_var_any_ones]

abbrev Marked (N : ℕ) (v : Fin h → ℝ) (J : ℝ) :=
  Point N J (total (N-1) v) (total N v) (fun z => total N (vary z v)) (addGain N v)

theorem point_exists (hn : 2 ≤ N) (hv : ∀ i,0<v i) : ∃ J,Marked N v J := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let p : Fin (n+h) → ℝ := Append.list n (fun _ => 0)
  let a := Append.list n v
  have ha := list_pos n hv
  have hp : ∀ i,p i=0 ∨ a i=1 := by
    intro i;refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [p,a,Append.list]
  have hw (z : ℝ) (i : Fin (n+h)) :
      Append.list n (vary z v) i=z*a i+(1-z)*p i := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [p,a,Append.list,vary]
  have ht : 1 ≤ Mk_val n := by rw [← Mk_val_one];exact Mk_val_mono (by omega)
  refine point_of_mark a p (fun z => Append.list n (vary z v)) _ _ ha hp hw ?_ ?_
    (by rw [Nat.succ_sub_one];rfl) ?_ (snoc_unit_prefix n (fun i => (hv i).le)).symm ?_ ?_ ?_
  · push_cast;linarith
  · simp [p,Append.list,Fin.sum_univ_add]
  · rw [Nat.succ_sub_one]
    exact ht.trans (prefix_Mk_le (fun i => (hv i).le))
  · intro z hz;exact snoc_unit_prefix _ (fun i => mul_nonneg hz (hv i).le)
  · rw [total_zero]
    exact prefix_Mk_le (fun i => (hv i).le)
  intro b hb
  rw [prefix_two n hv hb,addGain]

def marked (N : ℕ) (v : Fin h → ℝ) : ℝ :=
  if H : ∃ J,Marked N v J then Classical.choose H else 0

lemma marked_spec (hn : 2 ≤ N) (hv : ∀ i,0<v i) : Marked N v (marked N v) := by
  rw [marked,dite_eq_left (point_exists hn hv)]
  exact Classical.choose_spec _

end
end MaynardTaoAnalytic.Relative.Adapt

