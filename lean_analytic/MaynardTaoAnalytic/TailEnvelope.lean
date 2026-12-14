module

public import MaynardTaoAnalytic.TierCharge

@[expose] public section

/-! A step-function majorant for the threshold probabilities.
Three cuts in the second tier keep the cost of a large coordinate
paired with the missing light vertices forced by its non-neighbours. -/
namespace MaynardTaoAnalytic.Tail
open Finset Real Packing
open scoped Classical

structure Envelope (T m U R v : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  mx : 8 ≤ m
  ht : 0 < T
  xl : exp (-T) ≤ x
  xu : x < 1
  yl : exp (-T*(13/12)) ≤ y
  zl : exp (-T*(29/21)) ≤ z
  xy : y ≤ x
  yz : z ≤ y
  zz : x^2 ≤ z
  pl : exp (-T*(12/13)) ≤ p
  ql : exp (-T*(21/29)) ≤ q
  al : exp (-T*(1/2)) ≤ a
  bl : exp (-T*(1/3)) ≤ b ∨ exp (-T*(4/(m-4))) ≤ b
  cl : exp (-T*(1/4)) ≤ c ∨ exp (-T*(4/(m-4))) ≤ c
  dl : exp (-T*(4/(m-4))) ≤ d
  ratio : (U+6)/6*x < 1
  tail0 : 0 ≤ R
  free : C2 U*(x-x^2) + C3 U*(x^2-x^3) + C4 U*(x^3-x^4) ≤ v-R
  h1 : p + (C2 U-1)*(x-x^2) + (C3 U-1)*(x^2-x^3) + (C4 U-1)*(x^3-x^4) ≤ v-R
  h2 : q + (C2 U-1)*(y-x^2) + (C3 U-1)*(x^2-x^3) + (C4 U-1)*(x^3-x^4) ≤ v-R
  h3 : a + (C2 U-1)*(z-x^2) + (C3 U-1)*(x^2-x^3) + (C4 U-1)*(x^3-x^4) ≤ v-R
  h4 : b + (C3 U-1)*(x^2-x^3) + (C4 U-1)*(x^3-x^4) ≤ v-R
  h5 : c + (C4 U-1)*(x^3-x^4) ≤ v-R
  h6 : d ≤ v-R

namespace Envelope
variable {T m U R v : ℝ} (e : Envelope T m U R v)

lemma xpos : 0 < e.x := (exp_pos _).trans_le e.xl

lemma diff3 : 0 ≤ e.x^2-e.x^3 :=
  sub_nonneg.mpr (pow_le_pow_of_le_one e.xpos.le e.xu.le (by decide))

lemma diff4 : 0 ≤ e.x^3-e.x^4 :=
  sub_nonneg.mpr (pow_le_pow_of_le_one e.xpos.le e.xu.le (by decide))

noncomputable def lightFee (t : ℝ) :=
  pay 0.48 (e.x-e.y) t + pay 0.42 (e.y-e.z) t + pay (1/3) (e.z-e.x^2) t +
    pay (1/4) (e.x^2-e.x^3) t + pay (1/5) (e.x^3-e.x^4) t

noncomputable def heavyFee (t : ℝ) :=
  pay 0.48 ((C2 U-1)*(e.x-e.y)) (1-t) + pay 0.42 ((C2 U-1)*(e.y-e.z)) (1-t) +
    pay (1/3) ((C2 U-1)*(e.z-e.x^2)) (1-t) + pay (1/4) ((C3 U-1)*(e.x^2-e.x^3)) (1-t) +
    pay (1/5) ((C4 U-1)*(e.x^3-e.x^4)) (1-t)

private lemma qle {t l p : ℝ} (hT : 0 < T) (ht : 0 < t) (_hl : 0 ≤ l)
    (h : t*(1+l) ≤ 1) (hp : exp (-T*l) ≤ p) : qThresh T t ≤ p := by
  rw [qThresh, ite_eq_left ht]
  refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hT.le))) hp
  rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ ht]
  linarith

lemma light_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    qThresh T t ≤ e.lightFee t + e.x^(max 5 ⌊t⁻¹⌋₊ - 1) := by
  have hbase : qThresh T t ≤ e.x^(⌊t⁻¹⌋₊-1) := by
    have hf := Nat.floor_le (inv_nonneg.mpr ht.le)
    have hi : 1 ≤ ⌊t⁻¹⌋₊ := Nat.le_floor (by
      rw [Nat.cast_one, one_le_inv₀ ht]; linarith)
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le e.xl _)
    rw [qThresh, ite_eq_left ht, ← exp_nat_mul, Nat.cast_sub hi, Nat.cast_one, exp_le_exp]
    nlinarith [e.ht]
  unfold lightFee pay
  by_cases hd : 1/5 < t
  · have hfloor : ⌊t⁻¹⌋₊ ≤ 5 := Nat.le_of_lt
      ((Nat.floor_lt (inv_nonneg.mpr ht.le)).mpr (by
        rw [inv_lt_iff_one_lt_mul₀ ht]; push_cast; linarith))
    rw [max_eq_left hfloor, show 5-1 = 4 by rfl, ite_eq_left hd]
    by_cases hc : 1/4 < t
    · rw [ite_eq_left hc]
      by_cases hb : 1/3 < t
      · rw [ite_eq_left hb]
        by_cases ha : 0.42 < t
        · rw [ite_eq_left ha]
          by_cases h : 0.48 < t
          · rw [ite_eq_left h]
            have hh := qle (l := 1) (p := e.x) e.ht ht (by norm_num) (by linarith) (by simpa using e.xl)
            linarith
          · rw [ite_eq_right h]
            linarith [qle e.ht ht (by norm_num) (by linarith) e.yl]
        · rw [ite_eq_right ha, ite_eq_right (by linarith : ¬ 0.48 < t)]
          linarith [qle e.ht ht (by norm_num) (by linarith) e.zl]
      · rw [ite_eq_right hb, ite_eq_right (by linarith : ¬ 0.42 < t),
          ite_eq_right (by linarith : ¬ 0.48 < t)]
        have h := qle (l := 2) (p := e.x^2) e.ht ht (by norm_num) (by linarith) (by
          rw [mul_comm, show (2:ℝ) = (2:ℕ) by norm_num, exp_nat_mul]
          exact pow_le_pow_left₀ (exp_pos _).le e.xl _)
        linarith
    · rw [ite_eq_right hc, ite_eq_right (by linarith : ¬ 1/3 < t),
        ite_eq_right (by linarith : ¬ 0.42 < t), ite_eq_right (by linarith : ¬ 0.48 < t)]
      have h := qle (l := 3) (p := e.x^3) e.ht ht (by norm_num) (by linarith) (by
        rw [mul_comm, show (3:ℝ) = (3:ℕ) by norm_num, exp_nat_mul]
        exact pow_le_pow_left₀ (exp_pos _).le e.xl _)
      linarith
  · have hfloor : 5 ≤ ⌊t⁻¹⌋₊ := Nat.le_floor (by
      rw [← one_div, le_div_iff₀ ht]; push_cast; linarith)
    simp only [hd, show ¬ 1/4 < t by linarith, show ¬ 1/3 < t by linarith,
      show ¬ 0.42 < t by linarith, show ¬ 0.48 < t by linarith, ↓reduceIte, zero_add,
      max_eq_right hfloor]
    exact hbase

lemma cap_exponent {t : ℝ} (hm : 8 ≤ m) (_ht : 0 < t) (hc : t ≤ 1-4/m) :
    t*(1+4/(m-4)) ≤ 1 := by
  have hp : 0 < m-4 := by linarith
  have h0 : 0 < m := by linarith
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+4/(m-4) by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma heavy_le {t : ℝ} (ht : 1/2 < t) (hc : t ≤ 1-4/m) :
    qThresh T t + e.heavyFee t ≤ v-R := by
  have ht0 : 0 < t := by linarith
  have hcap {p : ℝ} (hp : exp (-T*(4/(m-4))) ≤ p) : qThresh T t ≤ p :=
    qle e.ht ht0 (by have h := e.mx; exact div_nonneg (by norm_num) (by linarith))
      (cap_exponent e.mx ht0 hc) hp
  unfold heavyFee pay
  by_cases h1 : 0.48 < 1-t
  · simp only [h1, show 0.42 < 1-t by linarith, show 1/3 < 1-t by linarith,
      show 1/4 < 1-t by linarith, show 1/5 < 1-t by linarith, ↓reduceIte]
    linarith only [qle e.ht ht0 (by norm_num) (by linarith) e.pl, e.h1]
  rw [ite_eq_right h1]
  by_cases h2 : 0.42 < 1-t
  · simp only [h2, show 1/3 < 1-t by linarith, show 1/4 < 1-t by linarith,
      show 1/5 < 1-t by linarith, ↓reduceIte]
    linarith only [qle e.ht ht0 (by norm_num) (by linarith) e.ql, e.h2]
  rw [ite_eq_right h2]
  by_cases h3 : 1/3 < 1-t
  · simp only [h3, show 1/4 < 1-t by linarith, show 1/5 < 1-t by linarith, ↓reduceIte]
    linarith only [qle e.ht ht0 (by norm_num) (by linarith) e.al, e.h3]
  rw [ite_eq_right h3]
  by_cases h4 : 1/4 < 1-t
  · simp only [h4, show 1/5 < 1-t by linarith, ↓reduceIte]
    have h : qThresh T t ≤ e.b := e.bl.elim
      (fun h => qle e.ht ht0 (by norm_num) (by linarith) h) hcap
    linarith only [h, e.h4]
  rw [ite_eq_right h4]
  by_cases h5 : 1/5 < 1-t
  · rw [ite_eq_left h5]
    have h : qThresh T t ≤ e.c := e.cl.elim
      (fun h => qle e.ht ht0 (by norm_num) (by linarith) h) hcap
    linarith only [h, e.h5]
  rw [ite_eq_right h5]; linarith only [hcap e.dl, e.h6]

variable {k s : ℕ} {Γ : FinGraph k} {u : Fin k → ℝ}

lemma total_light (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) (hU : (s:ℝ) ≤ U) :
    let H := heavy u (1/2)
    ∑ i ∈ lights u, e.lightFee (u i) ≤
      ((s-H.card:ℕ):ℝ)*(v-R) + ∑ i ∈ H, e.heavyFee (u i) := by
  intro H
  have h1 := charge hΓ hcl hu (sub_nonneg.mpr e.xy)
    (x := 0.48) (by norm_num) (by norm_num) (bound_two hU)
  have h2 := charge hΓ hcl hu (sub_nonneg.mpr e.yz)
    (x := 0.42) (by norm_num) (by norm_num) (bound_two hU)
  have h3 := charge hΓ hcl hu (sub_nonneg.mpr e.zz)
    (x := 1/3) (by norm_num) (by norm_num) (bound_two hU)
  have h4 := charge hΓ hcl hu e.diff3
    (x := 1/4) (by norm_num) (by norm_num) (bound_three hU)
  have h5 := charge hΓ hcl hu e.diff4
    (x := 1/5) (by norm_num) (by norm_num) (bound_four hU)
  simp only [lightFee, heavyFee, sum_add_distrib]
  refine (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans ?_
  unfold H
  linarith only [mul_le_mul_of_nonneg_left e.free
    (Nat.cast_nonneg (α := ℝ) (s-(heavy u (1/2)).card))]

theorem mean_le (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) (hU : (s:ℝ) ≤ U)
    (hcap : ∀ i, u i ≤ 1-4/m) (hR : C5 U*e.x^4 ≤ s*R*(1-(U+6)/6*e.x)) :
    ∑ i, qThresh T (u i) ≤ s*v := by
  let H := heavy u (1/2)
  have hH : H.card ≤ s := hcl H (heavy_clique hΓ hu le_rfl)
  have hsplit : ∑ i, qThresh T (u i) =
      (∑ i ∈ H, qThresh T (u i)) + (∑ i ∈ lights u, qThresh T (u i)) := by
    have hdisj : Disjoint H (lights u) := by
      rw [disjoint_left]
      intro i hi hi'
      exact (mem_filter.mp hi').2.2.not_gt (mem_filter.mp hi).2
    rw [← sum_union hdisj]
    symm
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have h0 : ¬ 0 < u i := by
      intro h
      by_cases h' : 1/2 < u i
      · exact hi (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h'⟩)))
      · exact hi (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,h,le_of_not_gt h'⟩)))
    simp [qThresh, h0]
  have hheavy := sum_le_sum (s := H) (fun i hi =>
    e.heavy_le (mem_filter.mp hi).2 (hcap i))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hheavy
  have hlight := sum_le_sum (s := lights u) fun i hi =>
    e.light_le (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
  rw [sum_add_distrib] at hlight
  have hpay := e.total_light hΓ hcl hu hU
  dsimp only at hpay
  change _ ≤ ((s-H.card:ℕ):ℝ)*(v-R) + ∑ i ∈ H, e.heavyFee (u i) at hpay
  rw [Nat.cast_sub hH] at hpay
  rw [hsplit]
  linarith only [hheavy, hlight, hpay, deep_cost hΓ hcl hu e.xpos hU e.ratio hR]

end Envelope
end MaynardTaoAnalytic.Tail
