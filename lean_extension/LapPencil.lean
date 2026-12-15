module

public import LapEdge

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

/-! Finite linear combinations of the monomials, with signed
coefficients. -/
variable {n : ℕ} {a z R : ℝ} {ι : Type} [Fintype ι]

structure Pencil (ι : Type) where
  key : ι → Key
  v : ι → ℝ
  order : ∀ i,(key i).2 ≤ 1

namespace Pencil
variable (b : Pencil ι)

def form (F : Key → Key → ℝ) :=
  ∑ i,∑ j,(b.v i*b.v j)*F (b.key i) (b.key j)

def trial (a R : ℝ) : Profile :=
  fun _ X => ∑ i,b.v i * mono a (b.key i) R X

lemma form_congr {F G : Key → Key → ℝ} (h : ∀ i j : Key,i.2 ≤ 1 → j.2 ≤ 1 → F i j = G i j) :
    b.form F = b.form G :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (b.v i*b.v j * ·) (h _ _ (b.order i) (b.order j))

lemma form_eval {α : Type} [MeasureSpace α] {F : Key → Key → α → ℝ} {V : Key → Key → ℝ}
    (h : ∀ i j : Key,i.2 ≤ 1 → j.2 ≤ 1 → Evaluates (F i j) (V i j)) :
    Evaluates (fun x => b.form (fun i j => F i j x)) (b.form V) :=
  Evaluates.fin Finset.univ fun i _ => Evaluates.fin Finset.univ fun j _ =>
    (h _ _ (b.order i) (b.order j)).scale _

lemma form_pull (F : Key → Key → ℝ) (c : ℝ) :
    b.form (fun i j => c*F i j) = c*b.form F := by
  simp only [form,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma form_limit {α : Type} {l : Filter α} {F : α → Key → Key → ℝ} {V : Key → Key → ℝ}
    (h : ∀ i j : Key,i.2 ≤ 1 → j.2 ≤ 1 → Tendsto (fun x => F x i j) l (𝓝 (V i j))) :
    Tendsto (fun x => b.form (F x)) l (𝓝 (b.form V)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h _ _ (b.order i) (b.order j)).const_mul _

lemma valid {X : Vec n} (ha : 0 < a) (hx : b.trial a R n X ≠ 0) :
    X ∈ scaledSimplex n R ∧ X ∈ Ladder.hard n a ∧ 0 < R := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact mono_good ha (right_ne_zero_of_mul hi)

lemma fit (ha : 0 < a) (R : ℝ) (n : ℕ) : Fit R (b.trial a R n) := by
  have h (s : Finset ι) :
      BFn (fun X : Vec n => ∑ i ∈ s,b.v i*mono a (b.key i) R X) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty];exact BFn.const _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((mono_fit ha _ _ _).scale (b.v i)).toBFn.add ih
  exact ⟨h _,fun _ hx => (b.valid ha hx).1⟩

lemma sym (a R : ℝ) (n : ℕ) : Sym (b.trial a R n) := by
  intro X σ
  exact Finset.sum_congr rfl fun i _ => congrArg (b.v i * ·)
    (mono_sym a (b.key i) R X σ)

lemma mixed_eq (a : ℝ) (R : ℝ) (n : ℕ) (i j : Key) :
    mixedTerm a i j n R =
      dot (fun X : Vec n => √(↑(n+1:ℕ):ℝ)*marginal (mono a i R) X) (mono a j R) := by
  apply integral_congr_ae
  filter_upwards with X
  unfold edge
  rw [integral_mul_const,integral_const_mul]
  rfl

lemma marginal_trial (ha : 0 < a) (R : ℝ) (n : ℕ) (X : Vec n) :
    marginal (b.trial a R (n+1)) X =
      ∑ i,b.v i*marginal (mono a (b.key i) R) X := by
  change (∫ t,∑ i,b.v i*row (mono a (b.key i) R) t X) = _
  rw [integral_finsetSum _ (fun i _ =>
    (Ladder.row_int (mono_fit ha (b.key i) (n+1) R) X).const_mul (b.v i))]
  simp only [integral_const_mul,marginal]
end Pencil

end
end XorOpenProblems.Laplace
