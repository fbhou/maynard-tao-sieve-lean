module

public import MaynardTaoAnalytic.LayerDual
public import MaynardTaoAnalytic.ShiftRows

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact decomposition of the two-coordinate dual trial. -/
open Set
variable {n : ℕ} {F : Vec (n+1) → ℝ} {B d y c : ℝ} {v : ℝ → ℝ}

def cross (F : Vec (n+1) → ℝ) (y : ℝ) :=
  ∫ t in Icc (0:ℝ) 1,corr F t (t+y)
def edge (B : ℝ) (F : Vec (n+1) → ℝ) (y : ℝ) :=
  ∫ z in Icc (0:ℝ) y,response B F z
def outer (B : ℝ) (F : Vec (n+1) → ℝ) (v : ℝ → ℝ) (y : ℝ) :=
  ∫ t in Icc (0:ℝ) 1,2*v t*corr F t (t+y) - v t^2*response B F (t+y)
def penalty (F : Vec (n+1) → ℝ) (y c : ℝ) (v : ℝ → ℝ) :=
  ∫ t in Icc (0:ℝ) 1,(c+v t)^2*p F (t+y)

lemma Fit.outer_fn (hf : Fit 1 F) (B : ℝ) (hv : BFn v) :
    BFn (fun z : ℝ × ℝ => 2*v z.2*corr F z.2 (z.2+z.1) -
      v z.2^2*response B F (z.2+z.1)) :=
  (((BFn.const 2).mul (hv.comp measurable_snd)).mul
    (hf.corr_bdd.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst)))).sub
    ((hv.sq.comp measurable_snd).mul ((hf.resp_bdd B).comp (measurable_snd.add measurable_fst)))

lemma Fit.outer_bdd (hf : Fit 1 F) (B : ℝ) (hv : BFn v) : BFn (outer B F v) :=
  (hf.outer_fn B hv).integrate (volume.restrict (Icc (0:ℝ) 1))

lemma Fit.gain_eq (hf : Fit 1 F) (B d c : ℝ) (hy : 0 ≤ y) (hv : BFn v) :
    gain B d F y c v = 2*c*cross F y - c^2*edge B F y + outer B F v y -
      d*penalty F y c v := by
  let u := fun t => 2*v t*corr F t (t+y) - v t^2*response B F (t+y)
  have hc := ((hf.corr_shift y).intervalInt 0 1).integrable.const_mul (2*c)
  have he := (((hf.resp_bdd B).shift y).intervalInt 0 1).integrable.const_mul (c^2)
  have hu : BFn u := (hf.outer_fn B hv).comp (u:=fun t => (y,t)) (by fun_prop)
  have hi := (hu.intervalInt 0 1).integrable
  have hp := ((((BFn.const c).add hv).sq.mul (hf.p_bdd.shift y)).intervalInt 0 1).integrable
  have heq : gain B d F y c v =
      (∫ t in Icc (0:ℝ) 1,2*c*corr F t (t+y) + c^2*response B F (t+y) +
        u t - d*((c+v t)^2*p F (t+y))) - c^2*(B*mass (marginal F)) := by
    unfold gain
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    unfold u;ring
  rw [heq,integral_sub (plusInt (plusInt hc he) hi) (hp.const_mul _),
    integral_add (plusInt hc he) hi,integral_add hc he,integral_const_mul,
    integral_const_mul,integral_const_mul,hf.resp_shift B hy]
  unfold cross edge outer penalty u;ring

lemma Model.penalty_le {a : Fin (n+1) → ℝ} {T : ℝ} (hf : Model a T F)
    (hy : 0 ≤ y) (hv : BFn v) (c : ℝ) :
    penalty F y c v ≤ 2*c^2 + 2*∫ t in Icc (0:ℝ) 1,v t^2*p F (t+y) := by
  have hp := hf.toFit.p_bdd.shift y
  have hz := (hv.sq.mul hp).intervalInt 0 1
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (hf.p_shift_le hy)
    (by positivity : 0 ≤ 2*c^2)) _ |>.trans_eq (by rw [mul_one]))
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((hp.intervalInt _ _).integrable.const_mul _) (hz.integrable.const_mul _)]
  refine integral_mono ((((BFn.const c).add hv).sq.mul hp).intervalInt _ _)
    (plusInt ((hp.intervalInt _ _).integrable.const_mul _) (hz.integrable.const_mul _))
    (fun t => ?_)
  have ht : 0 ≤ p F (t+y) := mass_pos _
  nlinarith only [mul_nonneg ht (sq_nonneg (c-v t))]

end
end MaynardTaoAnalytic.Relative

