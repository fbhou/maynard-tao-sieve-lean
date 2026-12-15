module

public import KyCap

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! We work along those indices with an actual second eigenfunction
above the preceding norm. This filter is allowed to be empty at infinity. -/

def Active (n : ℕ) := Mk_val (n+2) < second (n+1)
def indices : Filter ℕ := atTop ⊓ Filter.principal {n | Active n}

lemma within : indices ≤ (atTop : Filter ℕ) := inf_le_left

lemma active_indices : ∀ᶠ n in indices,Active n :=
  Filter.Eventually.filter_mono (show indices ≤ Filter.principal {n|Active n} from inf_le_right)
    (Filter.eventually_principal.mpr fun _ h => h)

structure Approx (s : ∀ n,Tests n) (g ρ : ℝ) : Prop where
  ga : Tendsto (fun n => (s n).G.a) indices (𝓝 g)
  gc : Tendsto (fun n => (s n).G.c) indices (𝓝 g)
  gb : Tendsto (fun n => (s n).G.b) indices (𝓝 0)
  ka : Tendsto (fun n => (s n).K.a) indices (𝓝 ρ)
  kc : Tendsto (fun n => (s n).K.c) indices (𝓝 ρ)
  kb : Tendsto (fun n => (s n).K.b) indices (𝓝 0)

variable {s : ∀ n,Tests n} {g ρ : ℝ}

lemma Approx.det (h : Approx s g ρ) :
    Tendsto (fun n => (s n).G.det) indices (𝓝 (g^2)) := by
  have hx := (h.ga.mul h.gc).sub (h.gb.pow 2)
  rw [zero_pow two_ne_zero,sub_zero,←sq] at hx
  exact hx

lemma Approx.top (h : Approx s g ρ) :
    Tendsto (fun n => (s n).K.top) indices (𝓝 ρ) := by
  have hx := (h.ka.max h.kc).add h.kb.abs
  rw [max_self,abs_zero,add_zero] at hx
  exact hx

lemma Approx.bottom (h : Approx s g ρ) :
    Tendsto (fun n => (s n).G.bottom) indices (𝓝 g) := by
  have hx := (h.ga.min h.gc).sub h.gb.abs
  rw [min_self,abs_zero,sub_zero] at hx
  exact hx

lemma Approx.tr (h : Approx s g ρ) :
    Tendsto (fun n => (s n).G.tr (s n).K) indices (𝓝 (2*g*ρ)) := by
  have hx := ((h.gc.mul h.ka).sub ((h.gb.const_mul 2).mul h.kb)).add (h.ga.mul h.kc)
  rw [mul_zero,sub_zero,←two_mul,←mul_assoc] at hx
  exact hx

lemma Approx.ready (h : Approx s g ρ) (hg : 0 < g) (hp : 0 < ρ) :
    ∀ᶠ n in indices,(s n).admissible := by
  filter_upwards [h.ga.eventually (lt_mem_nhds hg),h.det.eventually
    (lt_mem_nhds (pow_pos hg 2)),h.bottom.eventually (lt_mem_nhds hg),
    h.top.eventually (lt_mem_nhds hp)] with n ha hd hb ht
  exact ⟨⟨ha,hd⟩,hb,le_of_lt ht⟩

lemma Approx.cost (h : Approx s g ρ) (hg : 0 < g) (hp : 0 < ρ)
    {e : ℕ → ℝ} (he : Tendsto e indices (𝓝 0)) :
    Tendsto (fun n => (s n).limitCost ρ (e n)) indices (𝓝 g) := by
  have hq := h.top.div h.bottom hg.ne'
  have ha := ((h.ga.mul_const ρ).sub h.tr).add (hq.mul h.det)
  rw [show g*ρ-2*g*ρ+ρ/g*g^2=0 by field_simp;ring] at ha
  have hb := ((h.ga.mul_const ρ).mul (drop_limit.mono_left within)).add ha.abs
  have hc := (hb.add h.tr.abs).add ((h.ga.add h.gc).const_mul (1/2-ρ))
  have hd := hc.add (he.mul ((h.ga.add h.gc).add (h.gb.abs.const_mul 2)))
  rw [abs_zero,abs_of_pos (show 0 < 2*g*ρ by positivity),mul_zero,
      zero_mul,show (0:ℝ)+0+2*g*ρ+(1/2-ρ)*(g+g)+0=g by ring] at hd
  exact hd

theorem active_bend (h : Approx s g ρ) (hg : 0 < g) (hp : 0 < ρ)
    {e : ℕ → ℝ} (he : Tendsto e indices (𝓝 0))
    (hh : ∀ᶠ n in indices,(s n).estimates ρ (e n))
    {C : ℝ} (hc : 1/g < C) : ∀ᶠ n in indices,bend n ≤ C := by
  have hx := (h.cost hg hp he).div h.det (pow_pos hg 2).ne'
  rw [show g/g^2 = 1/g by field_simp] at hx
  filter_upwards [hx.eventually (gt_mem_nhds hc),h.ready hg hp,hh] with n hv ha hh
  exact le_trans ((le_div_iff₀ ha.1.2).mpr
    (by rw [mul_comm];exact Tests.bound ha hh hp.le)) (le_of_lt hv)

end
end XorOpenProblems.Ky
