module

public import BandLift

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A bound on the centered interaction of two narrow lifts. -/

variable {a C : ℝ} {p q : ℝ → ℝ}

lemma Local.off (hp : Local a p) {s : ℝ} (h : s ∉ Icc 0 a) : p s = 0 :=
  not_ne_iff.mp (mt (hp.supp s) h)
lemma Local.allInt (hp : Local a p) (g : ℝ → ℝ) :
    (∫ t,p t*g t) = ∫ t in Icc 0 a,p t*g t := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  ext t
  by_cases h : t ∈ Icc 0 a
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hp.off h,zero_mul]

def MeanZero (a : ℝ) (p : ℝ → ℝ) := (∫ t in Icc 0 a,p t) = 0
def bill (a : ℝ) (p : ℝ → ℝ) := ∫ t in Icc 0 a,t*p t^2

lemma bill_nonneg (a : ℝ) (p : ℝ → ℝ) : 0 ≤ bill a p :=
  setIntegral_nonneg measurableSet_Icc fun _ h => mul_nonneg h.1 (sq_nonneg _)

lemma bill_int (hp : BFn p) (a : ℝ) :
    IntegrableOn (fun t => t*p t^2) (Icc 0 a) volume := by
  obtain ⟨M,hM,h⟩ := hp.bounded
  refine (integrableOn_const (C:=|a| * M^2) measure_Icc_lt_top.ne).mono'
    ((measurable_id'.mul (hp.meas.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (ht.2.trans (le_abs_self _)) (sq_le_sq.mpr
    ((h _).trans (le_abs_self _))) (sq_nonneg _) (abs_nonneg _)

def edge (a : ℝ) (p q : ℝ → ℝ) (K : ℝ × ℝ → ℝ) :=
  ∫ s in Icc 0 a,p s * ∫ t in Icc 0 a,q t*K (s,t)

def centered (K : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  (K z-K (z.1,0))-(K (0,z.2)-K (0,0))

structure Kernel (a C : ℝ) (K : ℝ × ℝ → ℝ) : Prop extends BFn K where
  pos : 0 ≤ C
  left : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, |K (s,t)-K (0,t)| ≤ C*s
  right : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, |K (s,t)-K (s,0)| ≤ C*t

variable {K : ℝ × ℝ → ℝ}

lemma centered_bdd (h : BFn K) : BFn (centered K) :=
  (h.sub (h.comp (measurable_fst.prodMk measurable_const))).sub
    ((h.comp (measurable_const.prodMk measurable_snd)).sub (BFn.const _))

lemma weighted_row (h : BFn K) (hq : BFn q) (a : ℝ) :
    BFn (fun s => ∫ t in Icc 0 a,q t*K (s,t)) :=
  ((hq.comp measurable_snd).mul h).integrate _

lemma centered_edge (h : BFn K) (hp : BFn p) (hq : BFn q)
    (h0 : MeanZero a p) (h1 : MeanZero a q) :
    edge a p q (centered K)=edge a p q K := by
  have hi (s : ℝ) := (hq.mul (h.comp (measurable_const (a:=s) |>.prodMk measurable_id'))).intervalInt 0 a
  have he (s : ℝ) : (∫ t in Icc 0 a,q t*(K (s,t)-K (s,0))) =
      ∫ t in Icc 0 a,q t*K (s,t) := by
    simp_rw [mul_sub]
    rw [integral_sub (hi s) ((hq.intervalInt 0 a).mul_const _),
        integral_mul_const,show (∫ t in Icc 0 a,q t)=0 from h1,zero_mul,sub_zero]
  have hm (s : ℝ) : IntegrableOn (fun t => q t*(K (s,t)-K (s,0))) (Icc 0 a) volume := by
    simp_rw [mul_sub]
    exact (hi s).sub ((hq.intervalInt _ _).mul_const _)
  have hh (s : ℝ) : (∫ t in Icc 0 a,q t * centered K (s,t)) =
      (∫ t in Icc 0 a,q t*K (s,t)) - (∫ t in Icc 0 a,q t*K (0,t)) := by
    unfold centered
    simp only [mul_sub (q _) (K _ - K _) (K _ - K _)]
    rw [integral_sub (hm s) (hm 0),he,he]
  unfold edge
  simp_rw [hh,mul_sub (p _)]
  rw [integral_sub ((hp.mul (weighted_row h hq a)).intervalInt _ _)
     ((hp.intervalInt 0 a).mul_const _),integral_mul_const,
     show (∫ t in Icc 0 a,p t)=0 from h0,zero_mul,sub_zero]

lemma Kernel.cost (h : Kernel a C K) (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a)
    (P Q : ℝ) :
    |P| * |Q*centered K (s,t)| ≤ 2*C*(s*P^2+t*Q^2) := by
  have h0 : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,hs.1.trans hs.2⟩
  have hu : |centered K (s,t)| ≤ 2*C*t := by
    unfold centered
    refine (abs_sub _ _).trans ?_
    linarith only [h.right s hs t ht,h.right 0 h0 t ht]
  have hv : |centered K (s,t)| ≤ 2*C*s := by
    have he : centered K (s,t) = (K (s,t)-K (0,t))-(K (s,0)-K (0,0)) := by
      unfold centered
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    linarith only [h.left s hs t ht,h.left s hs 0 h0]
  rw [abs_mul,← mul_assoc]
  have hc := h.pos
  rcases le_total |P| |Q| with hq|hp
  · have hl : |P| * |Q|≤Q^2 := by
      simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right hq (abs_nonneg Q)
    refine (mul_le_mul hl hu (abs_nonneg _) (sq_nonneg _)).trans ?_
    linarith only [mul_nonneg hc (mul_nonneg hs.1 (sq_nonneg P))]
  have hl : |P| * |Q|≤P^2 := by
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_left hp (abs_nonneg P)
  refine (mul_le_mul hl hv (abs_nonneg _) (sq_nonneg _)).trans ?_
  linarith only [mul_nonneg hc (mul_nonneg ht.1 (sq_nonneg Q))]

lemma edge_bound (h : Kernel a C K) (ha : 0 ≤ a) (hp : BFn p) (hq : BFn q)
    (h0 : MeanZero a p) (h1 : MeanZero a q) :
    |edge a p q K| ≤ 2*C*a*(bill a p+bill a q) := by
  have hmass : volume.real (Icc (0:ℝ) a) = a := by
    rw [Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ha]
  rw [← centered_edge h.toBFn hp hq h0 h1,edge,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (hp.mul (weighted_row (centered_bdd h.toBFn) hq a)).intervalInt 0 a
  have hg : IntegrableOn (fun s => 2*C*(a*(s*p s^2)+bill a q)) (Icc 0 a) volume :=
    (((bill_int hp a).const_mul _).add (integrableOn_const measure_Icc_lt_top.ne)).const_mul _
  refine le_trans (setIntegral_mono_on hi.norm hg measurableSet_Icc ?_) ?_
  swap
  · rw [integral_const_mul,integral_add ((bill_int hp a).const_mul _)
      (integrableOn_const measure_Icc_lt_top.ne),integral_const_mul,setIntegral_const,smul_eq_mul,hmass]
    unfold bill
    apply le_of_eq
    ring
  intro s hs
  rw [norm_mul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)).trans ?_
  have hr := (hq.mul ((centered_bdd h.toBFn).comp
      ((measurable_const (a:=s)).prodMk measurable_id'))).intervalInt 0 a
  have hk : IntegrableOn (fun t => 2*C*(s*p s^2+t*q t^2)) (Icc 0 a) volume :=
    ((integrableOn_const measure_Icc_lt_top.ne).add (bill_int hq a)).const_mul _
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hr.norm.const_mul _) hk measurableSet_Icc
    (fun t ht => by simpa only [Real.norm_eq_abs] using h.cost hs ht (p s) (q t))).trans ?_
  rw [integral_const_mul,integral_add (integrableOn_const measure_Icc_lt_top.ne)
    (bill_int hq a),setIntegral_const,smul_eq_mul,hmass,bill]

end
end XorOpenProblems.Count

