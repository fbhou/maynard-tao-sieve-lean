module

public import MaynardTaoAnalytic.TailEnvelope
public import MaynardTaoAnalytic.TailThreshold

@[expose] public section

/-! A weighted exponential majorant on integer counts. The factor for the
overshoot is optimized at the first five integers, so a separate Poisson
approximation and a Stirling estimate are unnecessary. -/
namespace MaynardTaoAnalytic.Tail
open Real Finset
open scoped Classical

structure RateTest (L W m v : ℝ) where
  K : ℝ
  rate : ℝ
  hv : 0 < v
  hv' : v ≤ 4/5
  scale : m-4 ≤ 3*L*(1-v)
  h0 : 1 ≤ K
  h1 : (1+2*W/3)*v ≤ K
  h2 : (1+2*W*2/3)*v^2 ≤ K
  h3 : (1+2*W*3/3)*v^3 ≤ K
  h4 : (1+2*W*4/3)*v^4 ≤ K
  nonneg : 0 ≤ rate
  bound : rate ≤ L*(v-1-log v)
  finish : K ≤ 0.666*exp rate

variable {L W m v : ℝ}

lemma RateTest.majorant (h : RateTest L W m v) (hw : 0 ≤ W) (j : ℕ) :
    (1+2*W*j/3)*v^j ≤ h.K := by
  by_cases hj : j ≤ 4
  · interval_cases j
    · simpa using h.h0
    · simpa using h.h1
    · simpa using h.h2
    · simpa using h.h3
    · simpa using h.h4
  have hj4 : 4 ≤ j := by omega
  clear hj
  induction j, hj4 using Nat.le_induction with
  | base => simpa using h.h4
  | succ j hj ih =>
    have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj
    rw [pow_succ', Nat.cast_succ, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h.hv.le _)).trans ih
    refine (mul_le_mul_of_nonneg_left h.hv' (by positivity)).trans ?_
    nlinarith

lemma mgf {k : ℕ} {p : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) :
    (∑ S : Finset (Fin k), bernoulliSubsetWeight p S * exp (t*S.card)) ≤
      exp ((∑ i, p i)*(exp t-1)) := by
  have hprod (S : Finset (Fin k)) : exp (t*S.card) = ∏ _i ∈ S, exp t := by
    rw [prod_const, ← exp_nat_mul, mul_comm]
  simp_rw [hprod]
  rw [bernoulli_prod_sum p (fun _ => exp t), sum_mul, Real.exp_sum]
  refine finset_prod_le_prod_nonneg univ (fun i _ => ?_) (fun i _ => ?_)
  · exact add_nonneg (sub_nonneg.mpr (hp1 i)) (mul_nonneg (hp0 i) (exp_pos _).le)
  · linarith [Real.add_one_le_exp (p i*(exp t-1))]

lemma RateTest.weighted_tail (h : RateTest L W m v) {s k : ℕ} {w r : ℝ}
    (hs : L ≤ s) (hW : 0 < W) (hm : 8 ≤ m)
    (hr : 0 ≤ r) (hwr : w ≤ W*exp r)
    {p : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hmean : (∑ i, p i) ≤ s*v*exp (-(3*r/(m-4)))) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin k) => s ≤ S.card),
      bernoulliSubsetWeight p S * (1 + 2*w*((S.card-s:ℕ):ℝ)/3)) ≤ 666/1000 := by
  let δ := 3*r/(m-4)
  let t := δ - log v
  let μ := ∑ i, p i
  have hv := h.hv
  have hv1 : v ≤ 1 := by linarith [h.hv']
  have hd : 0 ≤ δ := div_nonneg (by positivity) (by linarith)
  have ht : 0 ≤ t := sub_nonneg.mpr ((log_nonpos hv.le hv1).trans hd)
  have hK : 0 < h.K := by linarith [h.h0]
  have hr1 : 1 ≤ exp r := Real.one_le_exp_iff.mpr hr
  have hpt (j : ℕ) : (1+2*w*j/3)*exp (-t*j) ≤ h.K*exp r := by
    have he : exp (-t*j) ≤ v^j := by
      rw [show v^j = exp ((j:ℝ)*log v) by rw [exp_nat_mul,exp_log hv]]
      unfold t; exact exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have h₁ : 1+2*w*j/3 ≤ (1+2*W*j/3)*exp r := by
      linarith [mul_le_mul_of_nonneg_right hwr (Nat.cast_nonneg (α := ℝ) j)]
    refine (mul_le_mul h₁ he (exp_pos _).le (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.majorant hW.le _) (exp_pos _).le
  have hterm (S : Finset (Fin k)) (hsS : s ≤ S.card) :
      1+2*w*((S.card-s:ℕ):ℝ)/3 ≤ h.K*exp (r-t*s) * exp (t*S.card) := by
    have hh := mul_le_mul_of_nonneg_right (hpt (S.card-s))
      (exp_pos (t*((S.card-s:ℕ):ℝ))).le
    rw [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one, Nat.cast_sub hsS] at hh
    rw [mul_assoc h.K, ← exp_add, show r-t*s+t*S.card = r+t*(S.card-s:ℝ) by ring,
      exp_add, ← mul_assoc]
    rwa [Nat.cast_sub hsS]
  have hscale : r ≤ s*(1-v)*δ := by
    unfold δ
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have hs1 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hv1)
    linarith [mul_le_mul_of_nonneg_left h.scale hr, mul_le_mul_of_nonneg_left hs1 hr]
  have hrate : h.rate ≤ (s:ℝ)*(v-1-log v) :=
    h.bound.trans (mul_le_mul_of_nonneg_right hs (by linarith [log_le_sub_one_of_pos hv]))
  have hmu : μ*(exp t-1) ≤ (s:ℝ) - s*v*(1-δ) := by
    have h₁ : 0 ≤ exp t-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
    refine (mul_le_mul_of_nonneg_right hmean h₁).trans ?_
    have he : (s:ℝ)*v*exp (-δ)*exp t = s := by
      unfold t; rw [exp_sub, exp_log hv, exp_neg]; field_simp
    change (s:ℝ)*v*exp (-δ)*(exp t-1) ≤ _
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ))
      (show 0 ≤ (s:ℝ)*v by positivity)]
  have hpow : h.rate + (r-t*s) + μ*(exp t-1) ≤ 0 := by
    unfold t; linarith
  calc
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin k) => s ≤ S.card),
        h.K*exp (r-t*s) * (bernoulliSubsetWeight p S * exp (t*S.card)) := by
          refine sum_le_sum fun S hS => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hterm S (mem_filter.mp hS).2)
            (bernoulliSubsetWeight_nonneg hp0 hp1 _)
    _ ≤ ∑ S : Finset (Fin k), h.K*exp (r-t*s) * (bernoulliSubsetWeight p S * exp (t*S.card)) :=
          sum_le_univ_sum_of_nonneg fun S => mul_nonneg (by positivity)
            (mul_nonneg (bernoulliSubsetWeight_nonneg hp0 hp1 _) (exp_pos _).le)
    _ ≤ 0.666*exp h.rate * exp (r-t*s) * exp (μ*(exp t-1)) := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (mgf hp0 hp1 t) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.finish
              (exp_pos _).le) (exp_pos _).le)
    _ ≤ _ := by
          rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add, ← add_assoc]
          exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.666)
            (Real.exp_le_one_iff.mpr hpow)).trans (by norm_num)


/-- Data needed on a whole interval of residual indices. -/
structure Window (l u M : ℕ) where
  T : ℝ
  R : ℝ
  v : ℝ
  base : BaseTest (max l 52 - 1) T
  small : 52 ≤ l ∨ T ≤ 3.5931 ∨
      T*1000000000 + Packing.lowH 46 + 46 ≤ 3764000000 + (Packing.lowH (min (l-1) 46):ℝ)
  env : Envelope T M u R v
  tail : C5 u*env.x^4 ≤ l*R*(1-((u:ℝ)+6)/6*env.x)
  test : RateTest l (max u 52 : ℕ) M v

lemma Window.bound {l u M : ℕ} (h : Window l u M)
    {s r k : ℕ} (hlo : l ≤ s) (hhi : s ≤ u) (hh : residualMultiplier s ≤ M)
    (hs : 4 ≤ s) (hs' : s ≤ 9999) (hw : 37 ≤ r+s)
    {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    {z : Fin k → ℝ} (hz : z ∈ DetectorPolytope Γ)
    (hcap : ∀ i, z i ≤ 1-4/(residualMultiplier s:ℝ)) :
    (∑ S ∈ univ.filter (fun S : Finset (Fin k) => s ≤ S.card),
      bernoulliSubsetWeight (fun i => qThresh (Mk_val (r+s-1)) (z i)) S *
        (1 + 2*((r+s:ℕ):ℝ)*((S.card-s:ℕ):ℝ)/3)) ≤ 666/1000 := by
  let w := ((r+s:ℕ):ℝ)
  let W := ((max u 52:ℕ):ℝ)
  let t := max 0 (log (w/W))
  have hW : 0 < W := by unfold W; positivity
  have hw0 : 0 < w := by unfold w; positivity
  have ht : 0 ≤ t := le_max_left _ _
  have hwr : w ≤ W*exp t := by
    rw [mul_comm, ← div_le_iff₀ hW, ← log_le_iff_le_exp (div_pos hw0 hW)]
    exact le_max_right _ _
  have hT : h.T + 3/4*t ≤ Mk_val (r+s-1) :=
    threshold_lower (hlo.trans hhi) hw (by omega) h.base h.small
  have hM0 : (8:ℝ) ≤ M := h.env.mx
  have hM : 0 < (M:ℝ)-4 := by linarith
  have hm8 := (cap_endpoints_four_to_9999 hs hs').1
  have hcap' (i) : z i ≤ 1-4/(M:ℝ) :=
    (hcap i).trans (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by exact_mod_cast hh)) _)
  have hu1 (i) : z i ≤ 1 := (hcap' i).trans (sub_le_self _ (by positivity))
  refine h.test.weighted_tail (by exact_mod_cast hlo) hW
    hM0 ht hwr (fun i => qThresh_nonneg _ _) (fun i => qThresh_le_one (Mk_val_nonneg _) (hu1 i)) ?_
  have hR : C5 u*h.env.x^4 ≤ s*h.R*(1-((u:ℝ)+6)/6*h.env.x) :=
    h.tail.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hlo) h.env.tail0) (sub_nonneg.mpr h.env.ratio.le))
  have hmean := h.env.mean_le hΓ hcl hz (by exact_mod_cast hhi) hcap' hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmean (exp_pos _).le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  unfold qThresh; split_ifs with hzi
  · have hfac : 4/((M:ℝ)-4) ≤ (z i)⁻¹-1 := by
      rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ hzi]
      linarith [Envelope.cap_exponent hM0 hzi (hcap' i)]
    have hpos := (show 0 < 4/((M:ℝ)-4) by positivity).trans_le hfac
    rw [← exp_add, exp_le_exp]
    have he : 3/4*t * (4/((M:ℝ)-4)) = 3*t/((M:ℝ)-4) := by ring
    linarith [mul_le_mul_of_nonneg_right hT hpos.le,
      mul_le_mul_of_nonneg_left hfac (show 0 ≤ 3/4*t by positivity)]
  · rw [zero_mul]

end MaynardTaoAnalytic.Tail
