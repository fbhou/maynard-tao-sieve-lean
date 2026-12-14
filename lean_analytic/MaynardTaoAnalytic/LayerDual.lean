module

public import MaynardTaoAnalytic.SplitTrial

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Separate the two marginal squares. The comparison has a freely
chosen real coefficient on the old marginal, in each new section. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T d : ℝ} {F : Vec (n+1) → ℝ}

def value (a : Fin n → ℝ) (L : ℝ) (F G : Vec n → ℝ) :=
  2*dot G F + qForm a G - L*mass G

def gain (B d : ℝ) (F : Vec (n+1) → ℝ) (y c : ℝ) (v : ℝ → ℝ) :=
  (∫ t in Icc (0:ℝ) 1, 2*(c+v t)*corr F t (t+y) +
    (c^2-v t^2)*response B F (t+y) - d*(c+v t)^2*p F (t+y)) -
    c^2*(B*mass (marginal F))

theorem Model.layer_dual (hf : Model (Fin.snoc a B) T F)
    (hb : 0 ≤ B) {y : ℝ} (hy : 0 ≤ y) (d c : ℝ) {v : ℝ → ℝ} (hv : BFn v) :
    gain B d F y c v ≤ value (Fin.snoc a B) (T+d) F (layer F y (fun t => c+v t)) := by
  let k := fun t => c+v t
  let g := layer F y k
  let h := fun x => c*marginal F x
  have hg : Fit 1 g := (hf.toFit.layer (y:=y) ((BFn.const c).add hv)).widen (sub_le_self _ hy)
  have hh : Fit 1 h := hf.toFit.marg.scale c
  have hq := hg.q_dual a hb hh
  let U := fun t => qForm a (row g t)+2*B*dot (row g t) h
  have hu : IntegrableOn U (Icc (0:ℝ) 1) :=
    plusInt (hg.q_int a).integrableOn (((hg.dot_int hh).intervalInt 0 1).integrable.const_mul _)
  have hdot : IntegrableOn (fun t => dot (row g t) (row F t)) (Icc (0:ℝ) 1) :=
    (slice_integrable (Fin.last n) (hg.prod hf.toBFn)).integral_prod_left.integrableOn
  have h₁ : IntegrableOn (fun t => 2*dot (row g t) (row F t)) (Icc (0:ℝ) 1) :=
    hdot.integrable.const_mul _
  have he : gain B d F y c v =
      2*dot g F + (∫ t in Icc (0:ℝ) 1,U t) - (T+d)*mass g - c^2*(B*mass (marginal F)) := by
    rw [hg.dot_rows hf.toBFn,hg.mass_rows,← integral_const_mul,← integral_const_mul,
      ← integral_add h₁ hu,← integral_sub (plusInt h₁ hu) (hg.mass_int.integrableOn.const_mul _)]
    apply congrArg (fun r => r-c^2*(B*mass (marginal F)))
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have heq : row g t = fun x => k t * row F (t+y) x := layer_row F k ht y
    unfold U
    rw [heq,dot_scale,qForm_scale,dot_scale,mass_scale,dot_comm _ (row F t)]
    have hs : dot (row F (t+y)) h = c * dot (row F (t+y)) (marginal F) := by
      rw [dot_comm];unfold h;rw [dot_scale,dot_comm]
    rw [hs]
    have hr := hf.row_identity (t+y)
    unfold response p at hr
    unfold corr response p k
    linear_combination -(c+v t)^2 * hr
  have he' : mass h = c^2 * mass (marginal F) := mass_scale _ _
  rw [he'] at hq
  rw [he]
  change 2 * dot g F + _ - _ - _ ≤ 2 * dot g F + qForm (Fin.snoc a B) g - (T+d)*mass g
  unfold U
  linarith only [hq]

theorem Model.split_dual (hf : Model (Fin.snoc a B) T F)
    (hb : 0 ≤ B) {b : ℝ} (hb0 : 0 < b)
    (hM : M_var (Fin.snoc (Fin.snoc a B) b) ≤ T+d)
    {c : ℝ → ℝ} (hc : BFn c) {v : ℝ → ℝ → ℝ} (hv : BFn (fun p : ℝ × ℝ => v p.1 p.2))
    {L : ℝ → ℝ} (hl : IntegrableOn L (Icc (0:ℝ) 1))
    (h : ∀ y ∈ Icc (0:ℝ) 1, L y ≤ gain B d F y (c y) (v y)) :
    (∫ y in Icc (0:ℝ) 1,L y) ≤ 1/b := by
  let k := fun y t => c y+v y t
  let G := splitTrial F k
  have hg : Fit 1 G := hf.toFit.split ((hc.comp measurable_fst).add hv)
  have hh := hg.dual_trial (Fin.snoc a B) hb0 hf.toFit hM
  rw [hf.unit] at hh
  have h₁ := (((hg.dot_int hf.toFit).intervalInt 0 1).integrable.const_mul 2)
  have h₂ := (hg.q_int (Fin.snoc a B)).integrableOn (s:=Icc (0:ℝ) 1)
  refine le_trans ?_ hh
  refine setIntegral_mono_on hl (minusInt (plusInt h₁ h₂) (hg.mass_int.integrableOn.const_mul _))
    measurableSet_Icc (fun y hy => ?_)
  have hvy : BFn (v y) := hv.comp (u:=fun t => (y,t)) (by fun_prop)
  rw [show row G y = layer F y (k y) from split_row F k hy]
  exact (h y hy).trans (hf.layer_dual hb hy.1 d (c y) hvy)

end
end MaynardTaoAnalytic.Relative

