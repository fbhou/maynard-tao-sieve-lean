module

public import ShortLog
public import ShortPoint

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The integrated error term is uniform in the gap, with no
multiplication by its logarithm. -/
variable {n : ℕ} {B a : ℝ} {h : Vec (n+3) → ℝ} {F : Vec (n+4) → ℝ}

def front (B m : ℝ) (h : Vec (n+3) → ℝ) (F : Vec (n+4) → ℝ) :=
  ∫ t in Ioo 0 (Ky.width B n),valueAt m h (row F t)
def back (B m : ℝ) (h : Vec (n+3) → ℝ) (F : Vec (n+4) → ℝ) :=
  ∫ t in Ioo (Ky.width B n) 1,valueAt m h (row F t)
def toll (B : ℝ) (n : ℕ) := (1032*dim n+2)*Ky.width B n

lemma toll_zero (B : ℝ) : Tendsto (toll B) atTop (𝓝 0) := by
  have h := (width_tiny B).const_mul 1032
  have hh : Tendsto (Ky.width B) atTop (𝓝 0) := by
    refine ((width_tiny B).div_atTop dim_top).congr fun n => ?_
    rw [mul_div_cancel_left₀ _ (dim_pos _).ne']
  have ht := h.add (hh.const_mul 2)
  rw [mul_zero,mul_zero,zero_add] at ht
  exact ht.congr (fun n => by unfold toll;ring)

lemma cut_spec (s : Large B n) : Ky.width B n ∈ Icc (0:ℝ) 1 :=
  ⟨s.pos.le,by linarith only [s.short]⟩

lemma both (s : Large B n) (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) :
    score m h F = front B m h F + back B m h F := split_score m hh hf (cut_spec s)

lemma front_int (s : Large B n) (m : ℝ) (hh : Fit 1 h) (hf : Fit 1 F) :
    IntegrableOn (fun t => valueAt m h (row F t)) (Ioo 0 (Ky.width B n)) :=
  (score_int m hh hf).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (cut_spec s).2))

lemma front_le (s : Large B n) (ha : 0 ≤ a) (hh : Perp h) (hf : Fit 1 F) :
    mid n*front B (mid n+a) h F ≤ smallPrice n B a + toll B n := by
  have hm := mid_pos n
  have hi := (rec_int (add_pos_of_nonneg_of_pos ha (gap_pos (n+1))) hm
    (Ky.width B n)).mono_set Ioo_subset_Icc_self
  have hj := (integrableOn_const (C:=(1032*dim n+2)/mid n) (μ:=volume)
    (s:=Icc 0 (Ky.width B n)) isCompact_Icc.measure_lt_top.ne).mono_set Ioo_subset_Icc_self
  have hv := setIntegral_mono_on (front_int s (mid n+a) hh.fit hf) (hi.integrable.add hj)
    measurableSet_Ioo (fun _ ht => short_upper s ht ha hh (hf.row _))
  simp only [Pi.add_apply] at hv
  rw [integral_add hi hj,setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal s.pos.le] at hv
  refine (mul_le_mul_of_nonneg_left hv hm.le).trans ?_
  rw [mul_add,segment_eq s ha,toll]
  exact le_of_eq (by field_simp)

lemma front_ge (s : Large B n) (v : Wave n) (hv : v.lost=gap (n+1)) :
    smallPrice n B 0 - toll B n ≤ mid n*front B (mid n) v.raw (shortTest v) := by
  have hm := mid_pos n
  have hi := (rec_int (add_pos_of_nonneg_of_pos le_rfl (gap_pos (n+1))) hm
    (Ky.width B n)).mono_set Ioo_subset_Icc_self
  have hj := (integrableOn_const (C:=516*dim n/mid n) (μ:=volume)
    (s:=Icc 0 (Ky.width B n)) isCompact_Icc.measure_lt_top.ne).mono_set Ioo_subset_Icc_self
  have hh := setIntegral_mono_on (hi.integrable.sub' hj)
    (front_int s (mid n) v.good (short_fit v)) measurableSet_Ioo
    (fun _ ht => short_lower v hv ⟨ht.1,ht.2.trans_le (cut_spec s).2⟩)
  rw [integral_sub hi hj,setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal s.pos.le] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hm.le)
  rw [mul_sub,segment_eq s le_rfl,toll,mul_comm (Ky.width B n),←mul_assoc,
    mul_div_cancel₀ _ hm.ne']
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (by linarith only [dim_pos n]) s.pos.le) _

end
end XorOpenProblems.Transition
