module

public import MaynardTaoAnalytic.RowCopy

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A dimension-free bound on the last marginal. Copying a section
into an arbitrarily narrow strip preserves the core form exactly. -/
open Set Topology
variable {n : ℕ} {a : Fin n → ℝ} {B T : ℝ} {F : Vec (n+1) → ℝ}

lemma Model.copy_bound (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 ≤ B) (z : ℝ) {s : ℝ} (hs : 0 < s) :
    response B F z ≤ T+s*(T*p F z) := by
  let U := fun g => qForm a g + 2*B*dot g (marginal F)
  have hu (t : ℝ) : U (row F t) = T * p F t + response B F t := by
    have h := hf.row_identity t
    unfold U;unfold response at *;linarith
  have hi : BFn (fun t => U (row F t)) := by
    simp_rw [hu]
    exact ((BFn.const T).mul hf.toFit.p_bdd).add (hf.toFit.resp_bdd B)
  have hi' : (∫ t in Icc (0:ℝ) 1,U (row F t)) = T+B*mass (marginal F) := by
    simp_rw [hu]
    rw [integral_add ((hf.toFit.p_bdd.intervalInt _ _).integrable.const_mul _)
      ((hf.toFit.resp_bdd B).intervalInt _ _),integral_const_mul,hf.p_int]
    unfold response
    rw [integral_const_mul,← hf.toFit.dot_marg hf.toFit.marg,dot_self,mul_one]
  have hdup := hf.toFit.duplicate hs.le z
  have hle := (hdup.q_dual a hb hf.toFit.marg).trans (qForm_bound hdup (by positivity) (Fin.snoc a B))
  change (∫ t in Icc (0:ℝ) (1+s),U (row (duplicate F s z) t)) - _ ≤
    (1+s) * M_var (Fin.snoc a B) * _ at hle
  rw [duplicate_integral hs.le z (u:=U) hi,hu,hi',← ht,hdup.mass_rows,
    duplicate_integral hs.le z (u:=mass) hf.toFit.p_bdd,← hf.toFit.mass_rows,hf.unit] at hle
  apply le_of_mul_le_mul_left _ hs
  unfold p at *
  linarith only [hle]

/-- The estimate at zero, with the same constant on every section.
The argument does not differentiate the top eigenfunction. -/
theorem Model.boundary (hf : Model (Fin.snoc a B) T F)
    (ht : T = M_var (Fin.snoc a B)) (hb : 0 ≤ B) (z : ℝ) :
    response B F z ≤ T := by
  have h : Tendsto (fun s : ℝ => T+s*(T*p F z)) (𝓝[>] 0) (𝓝 T) := by
    have hc : Continuous (fun s : ℝ => T+s*(T*p F z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  exact ge_of_tendsto h (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hf.copy_bound ht hb z hs)

end
end MaynardTaoAnalytic.Relative

