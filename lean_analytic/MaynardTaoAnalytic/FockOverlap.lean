module

public import MaynardTaoAnalytic.FockLift

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The contracted vector retains a fixed fraction of the short
marginal on the radius interval [1,2]. -/
open Set ShortFiber
namespace Ground
variable {n : ℕ} (u : Ground n) {t y δ : ℝ}

def part (δ : ℝ) (x : Vec (n+1)) := cut δ (x 0)*u.raw x

lemma part_pos (δ : ℝ) (x : Vec (n+1)) : 0 ≤ u.part δ x := by
  unfold part cut;split
  · simpa using u.pos x
  · simp

lemma part_extend (δ : ℝ) : onSimplex (n+1) (u.part δ) = u.part δ := by
  ext x
  by_cases hx : x ∈ simplex (n+1)
  · rw [onSimplex,indicator_of_mem hx]
  · rw [onSimplex,indicator_of_notMem hx,part,u.off x hx,mul_zero]

lemma part_meas (δ : ℝ) : Measurable (u.part δ) :=
  ((cut_meas δ).comp (measurable_pi_apply _)).mul u.meas

lemma part_bound (δ : ℝ) (x : Vec (n+1)) : u.part δ x ≤ u.raw x := by
  unfold part cut;split
  · rw [one_mul]
  · rw [zero_mul]; exact u.pos x

lemma part_mass {T : ℝ} (hM : T = Mk_val (n+1)) (hT : 256 ≤ T)
    (hN : 42 ≤ log ((n+1:ℕ):ℝ)) (hd : δ = exp 42 / (((n+1:ℕ):ℝ)*T)) :
    1 / (((n+1:ℕ):ℝ)*T) ≤ J_func 0 (u.part δ) := by
  have hpos : 0 ≤ᵐ[μSimplex (n+1)] (u.v : Vec (n+1) → ℝ) := by
    filter_upwards [u.ae] with x hx;rw [hx];exact u.pos _
  have h := short_fiber_mass u.v u.unit hpos (hM.symm ▸ u.eig) hM hT hN hd 0
  have ha : (short 0 δ u.v : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] u.part δ := by
    filter_upwards [u.ae, short_ae 0 δ u.v] with x hx hy
    rw [hy,hx];rfl
  refine h.trans_eq ?_
  apply integral_congr_ae
  filter_upwards [T_congr 0 ha] with x hx
  exact congrArg (fun z : ℝ => z^2) hx

private lemma radius_power (ht : t ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (0:ℝ) (2*δ))
    (hd : ((n+1:ℕ):ℝ)*δ ≤ 1) (_hd' : δ ≤ 1/2) (hyt : t⁻¹*y ≤ δ) :
    √((t+y)^(n+1)) ≤ 2 * √(t^(n+1)) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have he : t+y ≤ t * exp δ := by
    rw [inv_mul_eq_div,div_le_iff₀ ht0] at hyt
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp δ) ht0.le]
  have hh := pow_le_pow_left₀ (show 0 ≤ t+y by linarith [hy.1]) he (n+1)
  rw [mul_pow,← exp_nat_mul] at hh
  have hb : exp (((n+1:ℕ):ℝ)*δ) ≤ 4 :=
    (exp_le_exp.mpr hd).trans (by linarith [exp_one_lt_d9])
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ t^(n+1) by positivity)]

lemma point_lower (ht : t ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (0:ℝ) (2*δ))
    (hd : ((n+1:ℕ):ℝ)*δ ≤ 1) (hd' : δ ≤ 1/2) (x : Vec n) :
    u.part δ ((0 : Fin (n+1)).insertNth (t⁻¹*y) x) / (2 * √(t^(n+1))) ≤
    u.lift (put 0 (point t x) y) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht' : t+y ∈ Icc (1:ℝ) 3 := ⟨by linarith [ht.1,hy.1],by linarith [ht.2,hy.2]⟩
  have hty : 0 < t+y := by linarith [ht'.1]
  let z : Vec (n+1) := (0 : Fin (n+1)).insertNth (t⁻¹*y) x
  have hz : (put 0 (point t x) y).2 = t • z := by
    ext j
    refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
    · simp only [z,put_self,Pi.smul_apply,smul_eq_mul,Fin.insertNth_apply_same,
        mul_inv_cancel_left₀ ht0.ne']
    · intro k; simp only [put,point,z,Pi.smul_apply,Fin.insertNth_apply_succAbove]
  have hr : rad (put 0 (point t x) y) = t+y := by rw [rad_put,rad_point,add_comm]
  by_cases hc : t⁻¹*y ≤ δ
  · have hle := u.dec z ((t+y)⁻¹*t) ⟨by positivity,by
      rw [inv_mul_eq_div,div_le_one hty];linarith [hy.1]⟩
    rw [lift,hr,ite_eq_left ht',hz,smul_smul]
    exact div_le_div₀ (u.pos _) ((u.part_bound δ z).trans hle) (by positivity)
      (radius_power ht hy hd hd' hc)
  · rw [part,cut,Fin.insertNth_apply_same,ite_eq_right hc,zero_mul,zero_div]
    exact u.lift_pos _

lemma part_fiber (ht : t ∈ Icc (1:ℝ) 2) (δ : ℝ) (x : Vec n) :
    (∫ y in Icc (0:ℝ) (2*δ), u.part δ ((0 : Fin (n+1)).insertNth (t⁻¹*y) x)) =
      t * T_op 0 (u.part δ) x := by
  have ht0 : 0 < t := by linarith [ht.1]
  let i : Fin (n+1) := 0
  have hs := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
    (fun a : ℝ => u.part δ (i.insertNth a x)) ht0.le
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at hs
  rw [T_op,u.part_extend,← hs,← integral_indicator measurableSet_Icc]
  congr 1;ext y
  by_cases hy : y ∈ Icc (0:ℝ) (2*δ)
  · rw [indicator_of_mem hy]
  rw [indicator_of_notMem hy]
  symm
  by_cases he : t⁻¹*y ≤ δ
  · have hnot : i.insertNth (t⁻¹*y) x ∉ simplex (n+1) := by
      intro h
      obtain ⟨_,ha,_⟩ := (mem_simplex_insertNth _ _ _).mp h
      rw [inv_mul_eq_div,div_le_iff₀ ht0] at he
      have hb : 0 ≤ y := nonneg_of_mul_nonneg_right ha (inv_pos.mpr ht0)
      have hc : 0 ≤ δ := le_trans ha (by rw [inv_mul_eq_div,div_le_iff₀ ht0]; exact he)
      exact hy ⟨hb,by linarith [mul_le_mul_of_nonneg_left ht.2 hc]⟩
    rw [part,u.off _ hnot,mul_zero]
  · rw [part,cut,show (i.insertNth (α:=fun _ => ℝ) (t⁻¹*y) x) 0 = t⁻¹*y by
      simp only [i,Fin.insertNth_apply_same],ite_eq_right he,zero_mul]

lemma contract_point (ht : t ∈ Icc (1:ℝ) 2) (hd : ((n+1:ℕ):ℝ)*δ ≤ 1)
    (hd' : δ ≤ 1/2) (x : Vec n) :
    t * T_op 0 (u.part δ) x / (2*√(t^(n+1))) ≤ D flat 0 (2*δ) u.lift (point t x) := by
  rw [← u.part_fiber ht,← integral_div,D]
  simp only [flat,one_mul]
  have hm : Measurable (fun y => u.part δ ((0:Fin (n+1)).insertNth (t⁻¹*y) x)) := by
    apply (u.part_meas _).comp
    refine Measurable.of_eval fun j => ?_
    refine (0:Fin (n+1)).succAboveCases ?_ ?_ j
    · simp only [Fin.insertNth_apply_same];fun_prop
    · intro k;simp only [Fin.insertNth_apply_succAbove];fun_prop
  obtain ⟨B,_,hb⟩ := u.bdd
  obtain ⟨C,_,hc⟩ := u.lift_good.bdd
  have hi : IntegrableOn (fun y => u.part δ ((0:Fin (n+1)).insertNth (t⁻¹*y) x))
      (Icc (0:ℝ) (2*δ)) volume := by
    refine (integrableOn_const (C:= B) (isCompact_Icc.measure_lt_top.ne : volume (Icc (0:ℝ) (2*δ)) ≠ ⊤)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (u.part_pos _ _)]
    exact (u.part_bound _ _).trans (hb _)
  have hj : IntegrableOn (fun y => u.lift (put 0 (point t x) y)) (Icc (0:ℝ) (2*δ)) volume := by
    have hx := (u.lift_good.meas.comp (put_meas 0)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun y : ℝ => (point t x,y)))
    refine (integrableOn_const (C:= C) (isCompact_Icc.measure_lt_top.ne : volume (Icc (0:ℝ) (2*δ)) ≠ ⊤)).mono'
      hx.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]; exact hc _
  exact setIntegral_mono_on (hi.div_const _) hj measurableSet_Icc fun y hy =>
    u.point_lower ht hy hd hd' x

end Ground
end
end MaynardTaoAnalytic.Fock
