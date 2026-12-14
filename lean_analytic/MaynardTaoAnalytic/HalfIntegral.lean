module

public import MaynardTaoAnalytic.KernelWeights

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact integrals of rational polynomials between half-integers. -/
open Certificate Set
namespace Grid

def integrateZ (d i : ℕ) (p : Z.Poly) :=
  adjust (fun j => (↑(d/(j+1) : ℕ):ℤ)) i p

lemma adjust_len (w : ℕ → ℤ) (i : ℕ) (p : Z.Poly) : (adjust w i p).length = p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => rw [adjust,List.length_cons,List.length_cons,ih]

lemma integrateZ_val (p : Z.Poly) (d i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ j < i+p.length,j+1 ∣ d) :
    d * (∫ t in Icc (0:ℝ) x,t^i * Z.val t p) = x^(i+1)*Z.val x (integrateZ d i p) := by
  unfold integrateZ
  induction p generalizing i with
  | nil => simp [adjust,Z.val]
  | cons a p ih =>
    have h₀ := hd i (by simp)
    have h₁ := ih (i+1) (by intro j hj;apply hd;simp only [List.length_cons];omega)
    have he (t : ℝ) : t^i*Z.val t (a::p) = a*t^i + t^(i+1)*Z.val t p := by rw [Z.val];ring
    have hi : IntegrableOn (fun t : ℝ => a*t^i) (Icc 0 x) :=
      (by fun_prop : Continuous (fun t : ℝ => a*t^i)).continuousOn.integrableOn_Icc
    have hv : IntegrableOn (fun t : ℝ => t^(i+1)*Z.val t p) (Icc 0 x) :=
      ((continuous_id.pow _) |>.mul (Z.continuous_val _)).continuousOn.integrableOn_Icc
    simp_rw [he]
    rw [integral_add hi hv,integral_const_mul,mul_add,h₁,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,integral_pow,
      zero_pow (Nat.succ_ne_zero _),sub_zero,adjust,Z.val,
      Int.cast_mul,Int.cast_natCast,Nat.cast_div h₀ (by positivity)]
    push_cast;ring

def scaledAt (a b : ℤ) : Z.Poly → ℤ
  | [] => 0
  | h::p => h*b^(p.length+1) + a*scaledAt a b p

lemma scaledAt_val (a b : ℤ) (hb : 0 < b) (p : Z.Poly) :
    (scaledAt a b p:ℝ) = (b:ℝ)^p.length * Z.val (a/(b:ℝ)) p := by
  induction p with
  | nil => simp [Z.val,scaledAt]
  | cons h p ih =>
    rw [scaledAt,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,ih,Z.val,List.length_cons]
    field_simp;ring

end Grid

namespace Witness
open Grid

def valAt (a : ℕ) (p : RP) : ℤ :=
  a*scaledAt a 2 (integrateZ p.num.length.factorial 0 p.num)
def intDen (p : RP) : ℕ := p.den*p.num.length.factorial*2^(p.num.length+1)

lemma valAt_eval (a : ℕ) (p : RP) :
    (valAt a p:ℝ) = (intDen p:ℝ) * ∫ t in Icc (0:ℝ) (a/2),p.ev t := by
  have hd (j) (hj : j < 0+p.num.length) : j+1 ∣ p.num.length.factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hv := integrateZ_val p.num _ 0 (show (0:ℝ) ≤ a/2 by positivity) hd
  simp only [pow_zero,one_mul,zero_add,pow_one] at hv
  rw [valAt,Int.cast_mul,Int.cast_natCast,scaledAt_val _ _ (by decide),
    Int.cast_natCast,Int.cast_ofNat]
  have hi : (integrateZ p.num.length.factorial 0 p.num).length = p.num.length := adjust_len _ _ _
  rw [hi]
  simp only [intDen,RP.ev,integral_div,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hp := p.den_pos
  field_simp
  linear_combination 2^(p.num.length+1)*(-hv)

def cuts (p : RP) (a b r : ℕ) :=
  decide (1000000*(valAt b p-valAt a p) ≤ (r:ℤ)*intDen p)

theorem cuts_correct {p : RP} {a b r : ℕ} (h : cuts p a b r = true) (hab : a ≤ b) :
    (∫ x in Icc ((a:ℝ)/2) (b/2),p.ev x) ≤ r/1000000 := by
  rw [cuts,decide_eq_true_eq] at h
  have hi : 0 < (intDen p:ℝ) := by have := p.den_pos;unfold intDen;positivity
  have h₀ : (1000000:ℝ)*(valAt b p-valAt a p) ≤ (r:ℝ)*intDen p := by exact_mod_cast h
  have ha : (0:ℝ) ≤ a/2 := by positivity
  have hb : (a:ℝ)/2 ≤ b/2 := by gcongr
  rw [valAt_eval,valAt_eval,row_join (R1.cont p.cont) ha hb] at h₀
  apply le_of_mul_le_mul_left _ hi
  linarith only [h₀]

end Witness

end
end MaynardTaoAnalytic.Quartic

