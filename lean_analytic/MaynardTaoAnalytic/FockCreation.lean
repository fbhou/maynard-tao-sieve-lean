module

public import MaynardTaoAnalytic.FockSlice

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Creation and contraction in a coordinate. The cutoff has not
been normalized, so the diagonal identity has factor δ. -/
open Set
variable {n : ℕ} {b δ : ℝ} {f : State n} {g : State (n+1)}

def dropAt (i : Fin (n+1)) (p : Space (n+1)) : Space n := (p.1,fun j => p.2 (i.succAbove j))
def put (i : Fin (n+1)) (p : Space n) (t : ℝ) : Space (n+1) := (p.1,i.insertNth t p.2)

@[simp] lemma dropAt_put (i : Fin (n+1)) (p : Space n) (t : ℝ) : dropAt i (put i p t) = p := by
  ext <;> simp [dropAt,put]

@[simp] lemma put_self (i : Fin (n+1)) (p : Space n) (t : ℝ) : (put i p t).2 i = t :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i t p.2

lemma rad_dropAt (i : Fin (n+1)) (p : Space (n+1)) : rad p = p.2 i + rad (dropAt i p) := by
  rw [rad,Fin.sum_univ_succAbove _ i,rad,dropAt];simp;ring

lemma rad_put (i : Fin (n+1)) (p : Space n) (t : ℝ) : rad (put i p t) = t + rad p := by
  rw [rad_dropAt i,dropAt_put,put_self]

structure Window where
  val : ℝ → ℝ
  meas : Measurable val
  pos : ∀ t, 0 ≤ val t
  le : ∀ t, val t ≤ 1

def flat : Window := ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩

variable (w : Window)

def C (w : Window) (i : Fin (n+1)) (δ : ℝ) (f : State n) : State (n+1) :=
  fun p => (Icc (0:ℝ) δ).indicator (fun t => w.val t * f (dropAt i p)) (p.2 i)
def D (w : Window) (i : Fin (n+1)) (δ : ℝ) (g : State (n+1)) : State n :=
  fun p => ∫ t in Icc (0:ℝ) δ, w.val t * g (put i p t)

lemma C_good (hf : Good b f) (i : Fin (n+1)) (hd : δ ≤ 1) : Good (b+1) (C w i δ f) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  constructor
  · have he : C w i δ f = {p : Space (n+1) | p.2 i ∈ Icc (0:ℝ) δ}.indicator (fun p => w.val (p.2 i) * f (dropAt i p)) := rfl
    rw [he]
    exact ((w.meas.comp (show Measurable (fun p : Space (n+1) => p.2 i) by fun_prop)).mul
      (hf.meas.comp (by unfold dropAt;fun_prop))).indicator
      (measurableSet_Icc.preimage (show Measurable (fun p : Space (n+1) => p.2 i) by fun_prop))
  · refine ⟨B,hB,fun p => ?_⟩
    by_cases hx : p.2 i ∈ Icc (0:ℝ) δ
    · rw [C,indicator_of_mem hx,abs_mul,abs_of_nonneg (w.pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (w.le _)).trans (h _)
    · rw [C,indicator_of_notMem hx,abs_zero];exact hB
  · intro p hp
    have hx : p.2 i ∈ Icc (0:ℝ) δ := by
      by_contra hn;exact hp (indicator_of_notMem hn _)
    rw [C,indicator_of_mem hx] at hp
    have hr := hf.supp _ (right_ne_zero_of_mul hp)
    refine ⟨hr.1,fun j => ?_,?_⟩
    · exact i.succAboveCases hx.1 (fun k => hr.2.1 k) j
    · rw [rad_dropAt i];linarith [hr.2.2,hx.2]

lemma put_meas (i : Fin (n+1)) : Measurable (fun p : Space n × ℝ => put i p.1 p.2) := by
  unfold put
  refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun j => ?_)
  refine i.succAboveCases ?_ ?_ j
  · simp only [Fin.insertNth_apply_same]; exact measurable_snd
  · intro l; simp only [Fin.insertNth_apply_succAbove];fun_prop

lemma D_good (hg : Good b g) (i : Fin (n+1)) (δ : ℝ) : Good b (D w i δ g) := by
  obtain ⟨B,hB,h⟩ := hg.bdd
  constructor
  · exact ((w.meas.comp measurable_snd).mul (hg.meas.comp (put_meas i))).stronglyMeasurable.integral_prod_right'.measurable
  · refine ⟨B*(volume.real (Icc (0:ℝ) δ)),by positivity,fun p => ?_⟩
    rw [D,← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (by simp)
      (fun t _ => by
                     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w.pos _)]
                     exact (mul_le_of_le_one_left (abs_nonneg _) (w.le _)).trans (h _))
  · intro p hp
    by_contra hn
    apply hp;unfold D
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    by_contra hne
    have hr := hg.supp _ (right_ne_zero_of_mul hne)
    apply hn
    refine ⟨hr.1,fun j => ?_,?_⟩
    · simpa only [put,Fin.insertNth_apply_succAbove] using hr.2.1 (i.succAbove j)
    · have hh := hr.2.2;rw [rad_put] at hh;linarith [ht.1]

lemma create_adjoint (i : Fin (n+1)) (hf : Good b f) (hg : Good (b+1) g) (hd : δ ≤ 1) :
    pair (C w i δ f) g = pair f (D w i δ g) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_piFinSuccAbove
    (fun _ => ℝ) i).symm
  let F (p : Space (n+1)) := (C w i δ f p)*g p
  have hi : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod];exact ((C_good w hf i hd).mul hg).int
  have hj : Integrable (fun p : Space n => f p * D w i δ g p) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hf.mono (by linarith : b ≤ b+1)).mul (D_good w hg i δ)).int
  unfold pair
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod,integral_prod _ hi,integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with s hs
  have hint : Integrable (fun p : ℝ × Vec n => F (s,e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hs
  change (∫ x, F (s,x)) = _
  rw [← hmp.integral_comp' (g := fun x => F (s,x)),Measure.volume_eq_prod,integral_prod_symm _ hint]
  congr 1;ext x
  change (∫ t, C w i δ f (put i (s,x) t) * g (put i (s,x) t)) = f (s,x)*D w i δ g (s,x)
  rw [D,← integral_const_mul,← integral_indicator measurableSet_Icc]
  congr 1;ext t
  rw [C,put_self,dropAt_put]
  by_cases ht : t ∈ Icc (0:ℝ) δ <;> simp [ht,mul_left_comm,mul_assoc]

lemma DC_diag (i : Fin (n+1)) (hd : 0 ≤ δ) (f : State n) :
    D flat i δ (C flat i δ f) = fun p => δ*f p := by
  ext p
  simp only [D,show ∀ t, flat.val t = 1 from fun _ => rfl,one_mul]
  have he (t) (ht : t ∈ Icc (0:ℝ) δ) : C flat i δ f (put i p t) = f p := by
    rw [C,put_self,dropAt_put,indicator_of_mem ht,show flat.val t = 1 from rfl,one_mul]
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => f p) he,setIntegral_const,
    smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hd]

end
end MaynardTaoAnalytic.Fock
