module

public import LapInsert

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

/-! The remaining slack integral on an edge contains just one
ordinary binomial expansion. -/
variable {n : ℕ} {a z : ℝ} {i j : Key}

def edgeMon (a z : ℝ) (i j : Key) (k : ℕ) (p : ℝ × (Vec n × ℝ)) :=
  (j.1.choose k:ℝ)*((fall z p.1*positivePower (i.1+(j.1-k)) p.1)*
    (vol a z (i.2+j.2) p.2.1 * (atom a z p.2.2*p.2.2^(k+1)) +
      (i.2:ℝ)*(vol a z j.2 p.2.1 * (atom a z p.2.2*p.2.2^(k+3)))))

def edgeValue (a z : ℝ) (i j : Key) (n k : ℕ) :=
  (j.1.choose k:ℝ)*(moment z (i.1+(j.1-k))*
    (bucket a z (i.2+j.2) n*mu a z (k+1) +
      (i.2:ℝ)*(bucket a z j.2 n*mu a z (k+3))))

lemma edgeMon_eval (ha : 0 < a) (hz : 0 < z) (i j : Key) (n k : ℕ) :
    Evaluates (edgeMon (n:=n) a z i j k) (edgeValue a z i j n k) :=
  ((power_eval hz _).tensor
    (((bucket_eval ha hz (i.2+j.2) n).tensor (atom_eval ha hz (k+1))).add
      (((bucket_eval ha hz j.2 n).tensor (atom_eval ha hz (k+3))).scale _))).scale _

lemma kernel_sum (a z : ℝ) (i j : Key) (p : ℝ × (Vec n × ℝ)) :
    (∑ k ∈ Finset.range (j.1+1),edgeMon a z i j k p) =
      kernel a z i j p.1 p.2.1 p.2.2 := by
  unfold kernel
  rw [add_pow,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold edgeMon
  rcases le_or_gt p.1 0 with h|h
  · simp [power_off h]
  rw [power_at h,power_at h,pow_add,pow_add,pow_add]
  ring

def mixedVal (z a : ℝ) (i j : Key) (n : ℕ) :=
  ∑ k ∈ Finset.range (j.1+1),edgeValue a z i j n k

def mixedTerm (a : ℝ) (i j : Key) (n : ℕ) (R : ℝ) :=
  ∫ X : Vec n,∫ x,edge a i j R X x

lemma edge_meas (a z : ℝ) (i j : Key) (n : ℕ) :
    Measurable (fun p : ℝ × (Vec n × ℝ) => fall z p.1*edge a i j p.1 p.2.1 p.2.2) := by
  have he : Measurable (fun p : ℝ × (Vec n × ℝ) => append p.2.1 p.2.2) :=
    append_meas.comp measurable_snd
  exact ((fall_cont z).measurable.comp measurable_fst).mul
    ((measurable_const.mul (mono_meas a i measurable_fst he)).mul
      (mono_meas a j measurable_fst (measurable_fst.comp measurable_snd)))

lemma mixed_eval (ha : 0 < a) (hz : 0 < z) (hi : i.2 ≤ 1) (j : Key) (n : ℕ) :
    Evaluates (fun R => fall z R*mixedTerm a i j n R) (mixedVal z a i j n) := by
  have h : Evaluates (fun p : ℝ × (Vec n × ℝ) =>
      fall z p.1*edge a i j p.1 p.2.1 p.2.2) (mixedVal z a i j n) := by
    apply Evaluates.shear (S:=fun p => p.2+feature 1 p.1) (edge_meas _ _ _ _ _)
    refine (Evaluates.fin (Finset.range (j.1+1))
      (fun k _ => edgeMon_eval ha hz i j n k)).congr ?_ rfl
    intro p
    rw [kernel_sum,edge_shift ha hi]
  have hi := h.int
  rw [Measure.volume_eq_prod] at hi
  have he : (fun R : ℝ => ∫ p : Vec n × ℝ, fall z R*edge a i j R p.1 p.2)
      =ᵐ[volume] fun R => fall z R*mixedTerm a i j n R := by
    filter_upwards [hi.prod_right_ae] with r hr
    change Integrable (fun p : Vec n × ℝ => fall z r*edge a i j r p.1 p.2) volume at hr
    rw [Measure.volume_eq_prod] at hr
    rw [Measure.volume_eq_prod,integral_prod _ hr]
    simp only [mixedTerm,integral_const_mul]
  exact ⟨h.integrate.int.congr he,(integral_congr_ae he.symm).trans h.integrate.eq⟩

end
end XorOpenProblems.Laplace
