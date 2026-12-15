module

public import LadderCauchy
public import MaynardTaoAnalytic.RowCopy

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Small-coordinate cost in the selected window. The only factor
depending on the number of soft coordinates cancels with a binomial
coefficient when the marginal is normalized. -/
variable {n j k : ℕ} {T a η w b : ℝ} {F : Vec (n+1) → ℝ}
    {X : Vec j}

def lineAt (e : Layout j k n) (F : Vec (n+1) → ℝ) (X : Vec j) (p : ℝ × Vec k) :=
  F (Rates.join p.1 (pack e X p.2))

def normAt (a : ℝ) (e : Layout j k n) (F : Vec (n+1) → ℝ) (X : Vec j) :=
  lengthAt (volume.restrict (soft k a)) (lineAt e F X)

lemma lineAt_bdd (hf : BFn F) (e : Layout j k n) (X : Vec j) : BFn (lineAt e F X) :=
  hf.comp (u:=fun p : ℝ × Vec k => Rates.join p.1 (pack e X p.2))
    (Rates.join_meas.comp (measurable_fst.prodMk
      ((pack_meas e).comp (measurable_const.prodMk measurable_snd))))

lemma normAt_bdd (hf : BFn F) (a : ℝ) (e : Layout j k n) (X : Vec j) :
    BFn (normAt a e F X) :=
  length_bfn (lineAt_bdd hf e X) (volume.restrict (soft k a))

lemma small_norm (hf : Windowed T a η w F) (ha : 0 < a)
    (e : Layout j k n) (hx : X ∈ hard j a)
    (hb : 0 < b) (hb' : (↑(n+1:ℕ):ℝ)*b = 1) :
    (↑(k+1:ℕ):ℝ)*(∫ t in Icc 0 a,normAt a e F X t)^2 ≤
    price a b * (1+w)*(∫ Z in soft (k+1) a,F (pack (addRight e) X Z)^2) := by
  have hw (Z) (hz : Z ∈ soft (k+1) a) (h : F (pack (addRight e) X Z) ≠ 0) :
      (∑ i,Z i) ≤ w := by
    rw [← spent_pack (addRight e) hx hz]
    exact (hf.band _ h).1
  have hc := soft_total (pack_bfn hf.toBFn (addRight e) X)
    (pack_sym_right hf.sym (addRight e) X) ha.le hw b
  simp only [add_right] at hc
  have hn : j+k=n := by simpa using Fintype.card_congr e
  have ht : (↑(k+1:ℕ):ℝ)*b ≤ 1 := by
    rw [←hb']
    apply mul_le_mul_of_nonneg_right _ hb.le
    exact_mod_cast (show k+1 ≤ n+1 by omega)
  have hu := small_cs (lineAt_bdd hf.toBFn e X) ha hb (volume.restrict (soft k a))
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc (price _ _)]
  exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left ht _) (integral_nonneg fun _ => sq_nonneg _))) (price_nn ha.le hb)

lemma binom_soft (e : Layout j k n) :
    (↑(n+1:ℕ):ℝ)*n.choose j = (↑(k+1:ℕ):ℝ)*(n+1).choose j := by
  have h : j+k=n := by simpa using Fintype.card_congr e
  have hh := Nat.choose_mul_succ_eq n j
  rw [show n+1-j=k+1 by omega,mul_comm,mul_comm ((n+1).choose j)] at hh
  exact_mod_cast hh

lemma binom_hard (n j : ℕ) :
    (↑(n+1:ℕ):ℝ)*n.choose j = (↑(j+1:ℕ):ℝ)*(n+1).choose (j+1) := by
  have hh := Nat.add_one_mul_choose_eq n j
  rw [mul_comm ((n+1).choose (j+1))] at hh
  exact_mod_cast hh

def softPrice (a b w : ℝ) := (price a b + 1 + w)/2

lemma paid_small (hf : Windowed T a η w F) (ha : 0 < a)
    (e : Layout j k n) (hx : X ∈ hard j a)
    (hb : 0 < b) (hb' : (↑(n+1:ℕ):ℝ)*b = 1) :
    √((↑(n+1:ℕ):ℝ)*n.choose j)*(∫ t in Icc 0 a,normAt a e F X t) ≤
    softPrice a b w * parts a F j X := by
  have hw := hf.index.1
  have hp := price_nn ha.le hb
  have hs : 0 ≤ softPrice a b w := by unfold softPrice;positivity
  have hd : price a b*(1+w) ≤ softPrice a b w^2 := by
    unfold softPrice
    linarith only [sq_nonneg (price a b-1-w)]
  apply le_of_sq_le_sq _ (mul_nonneg hs (parts_pos _ _ _ _))
  rw [mul_pow,sq_sqrt (by positivity),binom_soft e,parts_eq hf.sym (addRight e) hx,
    mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hu := small_norm hf ha e hx hb hb'
  have ht := hu.trans (mul_le_mul_of_nonneg_right hd (integral_nonneg fun _ => sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) ((n+1).choose j))]

end
end XorOpenProblems.Ladder
