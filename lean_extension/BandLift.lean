module

public import BandControl
public import MaynardTaoAnalytic.WeightedGround

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Unscaled lifts of a deleted maximizer. We use bounded test functions
in the marked position. The other variables keep their original scale. -/

variable {n : ℕ} {a : ℝ} {p q : ℝ → ℝ}

def eraseMap (i : Fin (n+1)) : C(↥(simplex (n+1)), ↥(simplex n)) where
  toFun x := ⟨fun j => x.1 (i.succAbove j), ⟨fun _ => x.2.1 _,by
    have hh := x.2.2
    rw [Fin.sum_univ_succAbove x.1 i] at hh
    exact (le_add_of_nonneg_left (x.2.1 _)).trans hh⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    exact fun j => (continuous_apply (i.succAbove j)).comp continuous_subtype_val

def node (i : Fin (n+1)) (v : CSimplex n) := v.compContinuous (eraseMap i)

lemma node_row (i : Fin (n+1)) (v : CSimplex n) (x : Vec (n+1))
    (hx : x ∈ simplex (n+1)) :
    extSimplex (node i v) x = extSimplex v (fun j => x (i.succAbove j)) := by
  rw [extSimplex_of_mem _ hx]
  exact (extSimplex_of_mem v (eraseMap i ⟨x,hx⟩).2).symm

def atom (i : Fin (n+1)) (v : CSimplex n) (p : ℝ → ℝ) (x : Vec (n+1)) :=
  p (x i)*extSimplex (node i v) x

lemma atom_fit (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) :
    Fit 1 (atom i v p) := by
  have hv := ext_fit (node i v)
  exact ⟨(hp.comp (measurable_pi_apply i)).mul hv.toBFn,
    fun x h => hv.supp _ (right_ne_zero_of_mul h)⟩

def wave (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) : L2Simplex (n+1) :=
  (atom_fit i v hp).trial.lift

lemma wave_ae (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) :
    (wave i v hp : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] atom i v p :=
  (atom_fit i v hp).trial.ae

lemma wave_ext (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) :
    onSimplex _ (wave i v hp) =ᵐ[volume] atom i v p := by
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp (wave_ae i v hp)] with x hx
  by_cases hm : x ∈ simplex (n+1)
  · rw [onSimplex,indicator_of_mem hm,hx hm]
  rw [onSimplex,indicator_of_notMem hm,atom,extSimplex_of_notMem _ hm,mul_zero]

lemma wave_add (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) (hq : BFn q) :
    wave i v (hp.add hq) = wave i v hp + wave i v hq := by
  apply Lp.ext
  filter_upwards [wave_ae i v (hp.add hq),wave_ae i v hp,wave_ae i v hq,
    Lp.coeFn_add (wave i v hp) (wave i v hq)] with x hx hy hz hh
  simp only [hx,hh,Pi.add_apply,hy,hz,atom,add_mul]

lemma wave_smul (i : Fin (n+1)) (v : CSimplex n) (hp : BFn p) (c : ℝ) :
    wave i v ((BFn.const c).mul hp) = c • wave i v hp := by
  apply Lp.ext
  filter_upwards [wave_ae i v ((BFn.const c).mul hp),wave_ae i v hp,
    Lp.coeFn_smul c (wave i v hp)] with x hx hy hz
  simp only [hx,hz,Pi.smul_apply,smul_eq_mul,hy,atom,mul_assoc]

structure Local (a : ℝ) (p : ℝ → ℝ) : Prop extends BFn p where
  supp : ∀ t, p t ≠ 0 → t ∈ Icc 0 a

def Free (a : ℝ) (v : CSimplex n) (r : L2Simplex (n+1)) :=
  ∀ (i : Fin (n+1)) (p : ℝ → ℝ) (hp : Local a p), ⟪wave i v hp.toBFn,r⟫ = 0

lemma free_band {v : CSimplex n} {r : L2Simplex (n+1)}
    (hr : Free a v r) (i : Fin (n+1)) (hp : BFn p) :
    ⟪wave i v hp,band i a r⟫ = 0 := by
  have hq : Local a ((Icc (0:ℝ) a).indicator p) :=
    ⟨hp.cut measurableSet_Icc,fun _ h => Set.mem_of_indicator_ne_zero h⟩
  have he : band i a (wave i v hp) = wave i v hq.toBFn := by
    apply Lp.ext
    filter_upwards [band_ae i a (wave i v hp),wave_ae i v hp,wave_ae i v hq.toBFn,
      ae_restrict_mem (simplex_measurableSet _)] with x hx h₁ h₂ hm
    rw [hx,h₁,h₂,atom,atom,ShortFiber.cut]
    split
    · rename_i h
      rw [indicator_of_mem (show x i ∈ Icc (0:ℝ) a from ⟨hm.1 i,h⟩),one_mul]
    · rename_i h
      rw [indicator_of_notMem (show x i ∉ Icc (0:ℝ) a from fun hz => h hz.2),zero_mul,zero_mul]
  rw [←band_symm,he]
  exact hr i _ hq

def pin (i : Fin (n+1)) (v : CSimplex n) (f : L2Simplex (n+1)) (t : ℝ) :=
  ∫ y, extSimplex v y * slice i (onSimplex (n+1) f) t y

lemma factor_row (i : Fin (n+1)) (v : CSimplex n) (f : L2Simplex (n+1)) (t : ℝ) (y : Vec n) :
    extSimplex (node i v) (i.insertNth t y) * onSimplex _ f (i.insertNth t y) =
      extSimplex v y * slice i (onSimplex (n+1) f) t y := by
  by_cases h : i.insertNth t y ∈ simplex (n+1)
  · rw [node_row i v _ h]
    simp only [Fin.insertNth_apply_succAbove,slice]
  simp [onSimplex,slice,h]

lemma pin_meas (i : Fin (n+1)) (v : CSimplex n) (f : L2Simplex (n+1)) :
    Measurable (pin i v f) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hm := ((ext_fit v).meas.comp measurable_snd).mul ((trial_ext f).meas.comp hp.measurable)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma pin_int (i : Fin (n+1)) (v : CSimplex n) (f : L2Simplex (n+1)) :
    Integrable (pin i v f) volume := by
  have hi : Integrable (fun x => extSimplex (node i v) x * onSimplex _ f x) volume :=
    (L2Simplex.integrable_onSimplex f).bdd_mul (ext_meas _).aestronglyMeasurable
      (Eventually.of_forall fun x => ext_bound _ x)
  have h := (slice_integrable i hi).integral_prod_left
  simp only [factor_row] at h
  exact h

lemma wave_pair (i : Fin (n+1)) (v : CSimplex n) (f : L2Simplex (n+1)) (hp : BFn p) :
    ⟪wave i v hp,f⟫ = ∫ t,p t*pin i v f t := by
  have hi := ((atom_fit i v hp).trial.mem.integrable_mul (Lp.memLp f))
  have hI : Integrable (fun x => atom i v p x * onSimplex _ f x) volume := by
    have he : (fun x => atom i v p x * onSimplex _ f x) =
        (simplex (n+1)).indicator (fun x => atom i v p x * f x) := by
      ext x
      by_cases h : x ∈ simplex (n+1) <;> simp [onSimplex,h]
    rw [he,integrable_indicator_iff (simplex_measurableSet _)]
    exact hi
  rw [L2Simplex.inner_eq_integral_onSimplex]
  refine Eq.trans (integral_congr_ae ((wave_ext i v hp).mul EventuallyEq.rfl)) ?_
  simp only [Pi.mul_apply]
  rw [slice_integral i hI]
  simp only [atom,Fin.insertNth_apply_same,mul_assoc,factor_row,pin,integral_const_mul]

theorem free_pin {v : CSimplex n} {r : L2Simplex (n+1)} (hr : Free a v r)
    (i : Fin (n+1)) : pin i v (band i a r) =ᵐ[volume] 0 := by
  let f := band i a r
  let p := fun t => if 0 ≤ pin i v f t then (1:ℝ) else -1
  have hp : BFn p := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const (pin_meas i v f))
      measurable_const measurable_const,1,zero_le_one,?_⟩
    intro t
    unfold p
    split <;> norm_num
  have he := free_band hr i hp
  rw [wave_pair] at he
  have hv : (fun t => p t*pin i v f t) = fun t => |pin i v f t| := by
    ext t
    unfold p
    split
    · rename_i ht
      rw [one_mul,abs_of_nonneg ht]
    · rename_i ht
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge ht)]
  change (∫ t, p t*pin i v f t) = 0 at he
  rw [hv] at he
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (pin_int i v f).abs).mp he
  filter_upwards [h] with t ht
  exact abs_eq_zero.mp ht


lemma trial_ext_back {d : ℕ} (f : L2Simplex d) : (trial_ext f).lift = f := by
  apply Lp.ext
  filter_upwards [(trial_ext f).ae,ae_restrict_mem (simplex_measurableSet d)] with x hx hm
  rw [hx,onSimplex,indicator_of_mem hm]

lemma trial_raw_ae {d : ℕ} {F : Vec d → ℝ} (hF : Trial F) :
    onSimplex _ hF.lift =ᵐ[volume] F := by
  filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp hF.ae] with x hx
  by_cases hm : x ∈ simplex d
  · rw [onSimplex,indicator_of_mem hm,hx hm]
  rw [onSimplex,indicator_of_notMem hm,not_ne_iff.mp (mt (hF.supp x) hm)]

lemma on_prev {v : CSimplex (n+2)} (hn : toL2 v ≠ 0)
    (he : A_u (units (n+2)) (toL2 v) = Mk_val (n+2) • toL2 v)
    {F : Vec (n+2) → ℝ} (hF : Trial F) (ho : (∫ y,extSimplex v y*F y) = 0) :
    (∑ j, energy j F) ≤ second n * ∫ y,F y^2 := by
  have ht := (Fhat_spec (units_pos (n+2))).2.2
  obtain ⟨c,hc⟩ := maximizer_unique (units_pos (n+2)) hn ht he
  have hh : ⟪toL2 v,hF.lift⟫ = 0 := by
    rw [L2Simplex.inner_eq_integral_onSimplex,←ho]
    exact integral_congr_ae ((Face.ext_ae v).mul (trial_raw_ae hF))
  have hu := Face.previous_upper (units_pos (n+2)) hF.lift
  rw [hc,real_inner_smul_right,real_inner_comm (toL2 v) hF.lift,
    hh,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,hF.norm,real_inner_comm] at hu
  simp only [A_u,units,FunLike.coe_sum,Finset.sum_apply,one_smul,inner_sum] at hu
  simp_rw [hF.energy_eq]
  exact hu

lemma core_sliced (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    ⟪f,T_del (units _) i f⟫ =
      ∫ t : ℝ, ∑ j,energy j (slice i (onSimplex (n+1) f) t) := by
  have ht := trial_ext f
  rw [core_sum,inner_sum,Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Fin.sum_univ_succAbove (fun j => ⟪f,A_op j f⟫) i,add_sub_cancel_left,
    integral_finsetSum _ (fun j _ => slice_energy_int ht i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← slice_energy ht i j,ht.energy_eq,trial_ext_back]

theorem free_control {v : CSimplex (n+2)} (hn : toL2 v ≠ 0)
    (he : A_u (units (n+2)) (toL2 v) = Mk_val (n+2) • toL2 v)
    {r : L2Simplex (n+3)} (hr : Free a v r) (i : Fin (n+3)) :
    gap n * ‖band i a r‖^2 ≤
       omitForm (Mk_val (n+2)) i (band i a r) (band i a r) := by
  let f := band i a r
  have ht := trial_ext f
  have hu : ⟪f,T_del (units _) i f⟫ ≤ second n * ‖f‖^2 := by
    rw [core_sliced,← L2Simplex.I_func_eq_norm_sq,I_func,
      slice_integral i ht.sq,← integral_const_mul]
    have hi := integrable_finsetSum Finset.univ (fun j _ => slice_energy_int ht i j)
    refine integral_mono_ae hi ((slice_integrable i ht.sq).integral_prod_left.const_mul _) ?_
    filter_upwards [ht.slice_ae i,free_pin hr i] with t h₁ h₂
    exact on_prev hn he h₁ h₂
  change gap n * ‖f‖^2 ≤ omitForm (Mk_val (n+2)) i f f
  rw [gap_eq,omitForm,real_inner_self_eq_norm_sq,unit_split i,inner_add_right,add_sub_cancel_right]
  linarith only [hu]

end
end XorOpenProblems.Count

