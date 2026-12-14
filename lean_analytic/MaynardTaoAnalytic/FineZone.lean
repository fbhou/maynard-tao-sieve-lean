module

public import MaynardTaoAnalytic.FineMesh

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Assemble the finite window once for a prescribed mass q.
The constants K and V are independent of n and of the list length. -/
variable {n k m j : ℕ} {K V ε q H C δ : ℝ}

namespace Fine
variable (F : Fine n m K V ε)
include F

lemma norm_lower : 2 ≤ Mk_val n := by
  have hn := F.start
  linarith only [F.logLo,log_prefix (by omega : 1 ≤ n)]

lemma level_bound (hj : j<m) : level n j*Mk_val n ≤ Mk_val n+V/2 := by
  have hp := F.norm_lower
  linarith only [mul_le_mul_of_nonneg_right (level_le hj n) (by linarith : 0 ≤ Mk_val n),
    F.vertical]

lemma level_cap (hj : j<m) (hv : V ≤ 1) : level n j ≤ 2 := by
  have hp := F.norm_lower
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Mk_val n)
  linarith only [F.level_bound hj,hv,hp]

lemma small (he : ε ≤ 1/8) : 1/(n:ℝ) ≤ smallTail n := by
  have h₀ : 0 ≤ smallTail n := by unfold smallTail;positivity
  have h₁ := mul_le_mul_of_nonneg_right he h₀
  have hi := F.initial
  rw [div_eq_mul_inv] at hi ⊢
  linarith only [hi,h₀,h₁]

lemma frame_exists (hv : V ≤ 1) (he : ε ≤ 1/8)
    (hk : n+k ≤ n^2) (hi : Mk_val (n+k) ≤ (1+ε)*Mk_val n) :
    Frame n k m (Mk_val n) (rho n) := by
  refine ⟨F.start,F.width,F.norm_lower,rfl,?_,fun _ hj => F.level_cap hj hv,F.wide.1,
    fun N hi hi' => F.wide.2 N hi (hi'.trans hk)⟩
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith)
    (by linarith [F.norm_lower]))

lemma drift_budget (he : 0 < ε) (hq : smallTail n ≤ q)
    (hk : span n k ≤ 2*(K*Mk_val n*q)) :
    2/(n:ℝ)+span n k*penalty m (rho n) ≤ ε*q := by
  have hr := F.wide.1
  have hq' : 0 ≤ q := le_trans (by unfold smallTail;positivity) hq
  have h₁ := F.initial.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hk (by unfold penalty;positivity : 0 ≤ penalty m (rho n))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right F.drift hq']

lemma assemble (he : 0 < ε) (he' : ε ≤ 1/8)
    (hd : 0 < δ) (hd' : δ ≤ ε) (hs : Uniform ε δ)
    (hK : 1 ≤ K) (hk : 8*(432*H*C+1) ≤ δ*ε*K)
    (hH : 2 ≤ H) (hc : 1 ≤ C) (hV : 0 < V) (hv : V ≤ ε) (hv' : V*C ≤ ε)
    (hu : 8*H ≤ Mk_val n) (hp : 1/Mk_val n ≤ δ)
    (hq : smallTail n ≤ q) (hq' : 2*K*q ≤ ε) (hb : cap H (C*q) ≤ V/4) :
    ∃ k, Zone n k m (Mk_val n) H (C*q) ε δ V q (rho n) := by
  have hq₀ := (F.small he').trans hq
  have hq0 : 0 ≤ q := le_trans (by positivity) hq₀
  have hU : C*q ≤ 1 := by
    unfold cap at hb
    linarith only [hb,hv,he',mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ C*q)]
  obtain ⟨k,hk₁,hk₂,hk₃,hk₄,hk₅⟩ := choose_span F.start F.logLo F.baseHi hK he' hq' hq₀
  have hv₀ : V ≤ 1 := by linarith
  refine ⟨k,F.frame_exists hv₀ he' hk₁ hk₅,he,he',hd,hd',hs,hH,hu,hp,hU,by linarith,
    hk₅,fun j hj => ?_,hv₀,hV.le,?_,hk₄,F.drift_budget he hq hk₃,?_⟩
  · linarith only [F.level_bound hj,hb,hV]
  · linarith only [mul_le_mul_of_nonneg_right hv' hq0]
  have hL := F.norm_lower
  have hL' : 0 ≤ Mk_val n := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hk (mul_nonneg hL' hq0)
  have h₂ := mul_le_mul_of_nonneg_left hk₂ (by positivity : 0 ≤ δ*ε)
  have h₃ := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) (mul_nonneg hL' hq0)
  unfold cap
  linarith only [h₁,h₂,h₃]

end Fine

end
end MaynardTaoAnalytic.Relative.Adapt

