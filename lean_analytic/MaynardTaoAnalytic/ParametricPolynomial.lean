module

public import MaynardTaoAnalytic.RationalPolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Polynomials in the fiber coordinate with rational polynomial
coefficients in the length parameter. -/
open Set Low

namespace Family
abbrev Poly := List RP

def ev (L x : ℝ) : Poly → ℝ
  | [] => 0
  | a::p => a.ev L+x*ev L x p

def add : Poly → Poly → Poly
  | [],q => q
  | a::p,[] => a::p
  | a::p,b::q => (a+b)::add p q

def scale (a : RP) : Poly → Poly
  | [] => []
  | b::q => (a*b)::scale a q

def times : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => add (scale a q) (0::times p q)

def reflect : Poly → Poly
  | [] => []
  | a::p =>
    let v := reflect p
    add (a::scale (-1) v) v

def dilateZ (d : ℕ) (v : RP) : Z.Poly → Poly
  | [] => []
  | a::p => (RP.frac a d * v)::dilateZ d (v*RP.X) p

def dilate (p : RP) : Poly := dilateZ p.den 1 p.num

def zero : Poly → Bool
  | [] => true
  | a::p => a.zero && zero p

def values (p : Poly) (L : ℝ) := fun x => ev L x p

lemma cont (p : Poly) (L : ℝ) : Continuous (values p L) := by
  unfold values
  induction p with
  | nil => exact continuous_const
  | cons a p ih => simp only [ev];fun_prop

lemma add_val (L x : ℝ) (p q : Poly) :
    ev L x (add p q) = ev L x p+ev L x q := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => rw [add,ev,ev,ev,ih,RP.ev_add];ring

lemma scale_val (L x : ℝ) (a : RP) (p : Poly) :
    ev L x (scale a p) = a.ev L * ev L x p := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih => rw [scale,ev,ev,RP.ev_mul,ih];ring

lemma times_val (L x : ℝ) (p q : Poly) :
    ev L x (times p q) = ev L x p * ev L x q := by
  induction p with
  | nil => simp [times,ev]
  | cons a p ih => rw [times,add_val,scale_val,ev,ev,RP.ev_zero,ih];ring

lemma reflect_val (L x : ℝ) (p : Poly) :
    ev L x (reflect p) = ev L (1-x) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [reflect,add_val,ev,ev,scale_val,ih,RP.ev_neg,RP.ev_one];ring

lemma dilate_val (p : RP) (L x : ℝ) : ev L x (dilate p) = p.ev (L*x) := by
  have hd := p.den_pos
  have h (q : Z.Poly) (v : RP) :
      ev L x (dilateZ p.den v q) = v.ev L*Z.val (L*x) q/p.den := by
    induction q generalizing v with
    | nil => simp [dilateZ,Z.val,ev]
    | cons a q ih =>
      rw [dilateZ,ev,RP.ev_mul,RP.ev_frac _ hd,ih,RP.ev_mul,RP.ev_X,Z.val]
      ring
  rw [dilate,h,RP.ev_one,one_mul];rfl

lemma zero_val {p : Poly} (hz : zero p = true) (L x : ℝ) : ev L x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [zero,Bool.and_eq_true] at hz
    rw [ev,RP.eval_zero hz.1,ih hz.2];ring

def antider (k : ℕ) : Poly → Poly
  | [] => []
  | a::p => a.divide (k+1)::antider (k+1) p
def atOne : Poly → RP
  | [] => 0
  | a::p => a + atOne p
def average (p : Poly) := atOne (antider 0 p)

lemma atOne_val (p : Poly) (L : ℝ) : (atOne p).ev L = ev L 1 p := by
  induction p with
  | nil => simp [atOne,ev]
  | cons a p ih => rw [atOne,RP.ev_add,ih,ev,one_mul]

lemma integrate (p : Poly) (L : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Icc (0:ℝ) x,t^k * ev L t p) = x^(k+1)*ev L x (antider k p) := by
  induction p generalizing k with
  | nil => simp [ev,antider]
  | cons a p ih =>
    have he (t : ℝ) : t^k * ev L t (a::p) = a.ev L * t^k + t^(k+1)*ev L t p := by
      rw [ev];ring
    have h₁ : IntegrableOn (fun t : ℝ => a.ev L*t^k) (Icc 0 x) :=
      (by fun_prop : Continuous (fun t : ℝ => a.ev L*t^k)).continuousOn.integrableOn_Icc
    have h₂ : IntegrableOn (fun t : ℝ => t^(k+1)*ev L t p) (Icc 0 x) :=
      ((continuous_id.pow _) |>.mul (cont p L)).continuousOn.integrableOn_Icc
    simp_rw [he]
    rw [integral_add h₁ h₂,integral_const_mul,ih,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx,integral_pow,zero_pow (Nat.succ_ne_zero _),
      sub_zero,antider,ev,RP.ev_divide _ (Nat.succ_pos k),Nat.cast_succ]
    ring

lemma int_val (p : Poly) (L : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Icc (0:ℝ) x,ev L t p) = x*ev L x (antider 0 p) := by
  simpa only [pow_zero,one_mul,Nat.zero_add,pow_one] using integrate p L 0 hx

lemma average_val (p : Poly) (L : ℝ) :
    (average p).ev L = ∫ t in I,ev L t p := by
  rw [average,atOne_val,int_val p L zero_le_one,one_mul]

end Family

end
end MaynardTaoAnalytic.Certificate

