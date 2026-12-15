module

public import LapValue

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

/-! Factorial measure of the ordered positions. It is convenient to
place the factorial in the density itself. -/
open Finset
variable {n : ℕ} {a z : ℝ}

def density (a z : ℝ) (X : Vec n) := (∏ i,atom a z (X i))/(n.factorial:ℝ)
def feature (r : ℕ) (X : Vec n) := ∑ i,(X i)^r
def vol (a z : ℝ) (p : ℕ) (X : Vec n) := density a z X * feature 2 X^p
def bucket (a z : ℝ) (p n : ℕ) := ∫ X : Vec n,vol a z p X
def cost (a z : ℝ) (p n : ℕ) := ∫ X : Vec n,vol a z p X*feature 1 X

lemma density_at (a z : ℝ) (i : Fin (n+1)) (t : ℝ) (X : Vec n) :
    density a z (i.insertNth t X) = atom a z t * density a z X / (↑(n+1:ℕ):ℝ) := by
  rw [density,density,Fin.prod_univ_succAbove _ i,Nat.factorial_succ]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Nat.cast_mul]
  ring

lemma feature_at (r : ℕ) (i : Fin (n+1)) (t : ℝ) (X : Vec n) :
    feature r (i.insertNth t X) = t^r+feature r X := by
  rw [feature,feature,Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

lemma atom_eval (ha : 0 < a) (hz : 0 < z) (r : ℕ) :
    Evaluates (fun x => atom a z x*x^r) (mu a z r) :=
  Evaluates.refl (atom_int ha hz r)

lemma insert_val (i : Fin (n+1)) {F : Vec (n+1) → ℝ} {c : ℝ}
    (h : Evaluates (fun p : ℝ × Vec n => F (i.insertNth p.1 p.2)) c) :
    Evaluates F c := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  exact ⟨(hp.integrable_comp_emb e.measurableEmbedding).mp h.int,
    (hp.integral_comp' F).symm.trans h.eq⟩

lemma density_empty (a z : ℝ) : Evaluates (density (n:=0) a z) 1 := by
  have hv : volume (Set.univ : Set (Vec 0)) = 1 := by
    have h : (Set.univ : Set (Vec 0)) = Set.pi Set.univ (fun _ : Fin 0 => (Set.univ : Set ℝ)) :=
      by ext;simp
    rw [h,volume_pi_pi]
    simp
  have : IsFiniteMeasure (volume : Measure (Vec 0)) := ⟨by rw [hv];simp⟩
  unfold density
  simp only [Finset.univ_eq_empty,Finset.prod_empty,Nat.factorial_zero,Nat.cast_one,div_one]
  exact ⟨integrable_const _,by rw [integral_const,Measure.real,hv];simp⟩

lemma density_eval (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    Evaluates (density (n:=n) a z) (mu a z 0 ^ n / (↑n.factorial:ℝ)) := by
  induction n with
  | zero => simpa using density_empty a z
  | succ n ih =>
    apply insert_val (Fin.last n)
    refine (((atom_eval ha hz 0).tensor ih).scale (↑(n+1:ℕ):ℝ)⁻¹).congr ?_ ?_
    · intro p
      rw [density_at,pow_zero,mul_one]
      ring
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

lemma bucket_zero (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    bucket a z 0 n = mu a z 0^n/(↑n.factorial:ℝ) := by
  simp only [bucket,vol,pow_zero,mul_one]
  exact (density_eval ha hz n).eq

lemma bucket_root (ha : 0 < a) (hz : 0 < z) :
    HasSum (bucket a z 0) (exp (mu a z 0)) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) (mu a z 0)
  rw [NormedSpace.expSeries_apply_eq_div',←Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun (fun n => bucket_zero ha hz n)

end
end XorOpenProblems.Laplace
