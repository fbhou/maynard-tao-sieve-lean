module

public import MaynardTaoAnalytic.CommonRegion

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A pointwise overlap bound on the common region. -/
open Set
variable {n : ℕ} {a r b α N : ℝ} {u v x y z : Vec n} {S : Finset (Fin n)}
    {G : Finset ℝ} {F H : Vec n → ℝ}

lemma Down.point (hF : Down F) (hb : 0 < b) (hx : x ∈ simplex n)
    (ht : Typical (quant b x) a) (hp : density b x ≤ 4*F x^2)
    (hy : ∀ i,0 ≤ y i) (hv : near (quant b y) (10*a)) (h : Below (quant b y) (quant b x))
    (hn : N = n) (hn0 : 0 < N) (ha : 0 < a) (ha' : a ≤ 1/1000) :
    exp (-280*price N a)*density b y ≤ 4*F y^2 := by
  have hz := hF.dominates hb (hn ▸ hn0) hx hy ht h
  exact (density_compare hb hx hy ht hv hn hn0 ha ha').trans
    (hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF.pos x) hz 2) (by norm_num)))

def overlap (N a : ℝ) := exp (-563*price N a)/4

lemma Reserve.common_point (hs : Reserve S a r) (hb : 0 < b)
    (hF : Down F) (hH : Down H) (hx : x ∈ simplex n) (hz : z ∈ simplex n)
    (hu : Typical (quant b x) a) (hv : Typical (quant b z) a)
    (hx' : density b x ≤ 4*F x^2) (hz' : density b z ≤ 4*H z^2)
    (hu' : low a (quant b x) ⊆ S) (hv' : low a (quant b z) ⊆ S)
    (hg : Grid α G) (ha : a = 10*α) (hn : N = n) :
    let d := squeeze S a r (quant b x) (quant b z)
    ∀ y,law b d y ≠ 0 → noise b d G y < α^2 →
      overlap N a * law b d y ≤ F y*H y := by
  intro d y hy hgood
  have hn0 : 0 < N := hn.symm ▸ hs.big
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hs.common hu hv hu' hv' hg ha hy hgood
  have hf := hF.point hb hx hu hx' h₀ h₃ h₁ hn hn0 hs.small hs.upper
  have hh := hH.point hb hz hv hz' h₀ h₃ h₂ hn hn0 hs.small hs.upper
  have he : exp (-280*price N a)*density b y ≤ 4*(F y*H y) := by
    rcases le_total (F y) (H y) with h|h
    · exact hf.trans (by nlinarith [mul_le_mul_of_nonneg_left h (hF.pos y)])
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right h (hH.pos y)])
  have hc : Cut d := hs.cut _ _
  have hvol := mul_le_mul_of_nonneg_left (hs.volume_bound hu hv hn) (hc.nonneg b y)
  have hl := hvol.trans (hc.le b y)
  have h₄ := (mul_le_mul_of_nonneg_left hl (exp_pos (-280*price N a)).le).trans he
  rw [mul_left_comm,← exp_add,show -280*price N a + -283*price N a =
    -563*price N a by ring] at h₄
  unfold overlap;linarith

lemma Down.prod_int (hF : Down F) (hH : Down H) :
    Integrable (fun y => F y*H y) volume ∧
      (∫ y,F y*H y) = ⟪hF.toTrial.lift,hH.toTrial.lift⟫ := by
  have he : (fun y => F y*H y) = (simplex n).indicator (fun y => F y*H y) := by
    ext x
    by_cases hx : x ∈ simplex n
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx,not_ne_iff.mp (mt (hF.supp x) hx),zero_mul]
  rw [he,integrable_indicator_iff (simplex_measurableSet n),
    integral_indicator (simplex_measurableSet n)]
  refine ⟨hF.toTrial.mem.integrable_mul hH.toTrial.mem,?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.toTrial.ae,hH.toTrial.ae] with y h₁ h₂
  rw [Real.inner_apply,h₁,h₂]

end
end MaynardTaoAnalytic.Gap

