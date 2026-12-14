module

public import MaynardTaoAnalytic.LayerPath

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Build a path without identifying Hilbert spaces in different
dimensions. A node records a witness in its original dimension. -/

variable {n r W : ℕ} {L t R : ℝ}

lemma select_path {X : Type} {a : ℕ → X → Prop} {b : X → X → Prop}
    {x₀ : X} (ha : a 0 x₀)
    (h : ∀ j < W, ∀ x,a j x → ∃ y,a (j+1) y ∧ b x y) :
    ∃ f : ℕ → X,(∀ j ≤ W,a j (f j)) ∧ (∀ j < W,b (f j) (f (j+1))) := by
  induction W with
  | zero =>
    refine ⟨fun _ => x₀,fun j hj => ?_,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    rw [Nat.eq_zero_of_le_zero hj];exact ha
  | succ W ih =>
    obtain ⟨f,hf,hb⟩ := ih fun j hj => h j (by omega)
    obtain ⟨y,h₁,h₂⟩ := h W (by omega) (f W) (hf _ le_rfl)
    refine ⟨Function.update f (W+1) y,?_,?_⟩
    · intro j hj
      by_cases he : j = W+1
      · rw [he,Function.update_self];exact h₁
      rw [Function.update_of_ne he];exact hf _ (by omega)
    · intro j hj
      rw [Function.update_of_ne (show j ≠ W+1 by omega)]
      by_cases he : j = W
      · rw [he,Function.update_self];exact h₂
      rw [Function.update_of_ne (show j+1 ≠ W+1 by omega)]
      exact hb _ (by omega)

def chainLoss (W : ℕ) (L : ℝ) := 2*W*width L
def floorEnergy (r W : ℕ) (L : ℝ) := Mk_val (r+1)-chainLoss W L
def edge (n r W : ℕ) (L t R : ℝ) :=
  (1-2*angleError L)*√((((n-r:ℕ):ℝ)*t*R)*floorEnergy r W L)

structure Plan (n r W : ℕ) (L t R : ℝ) : Prop where
  large : Zone L
  count : (↑(n+1:ℕ):ℝ) ≤ exp L
  levels : W ≤ r
  active : r ≤ n
  t_pos : 0 < t
  R_pos : 0 < R
  radius : R + ((n+1:ℕ):ℝ)*t ≤ 1
  base : L-2 ≤ Mk_val (r+1)
  small : chainLoss W L ≤ 1/(16*L^3)

def node (n r : ℕ) (L t R : ℝ) (j : ℕ) (u : Vec (n+1) → ℝ) :=
  ∃ m, m+j = r ∧ ∃ F : Vec (m+1) → ℝ, Step L (Mk_val (r+1)) j F ∧
    u = layer (n+1) t R F

namespace Plan
variable (p : Plan n r W L t R)
include p

lemma floor : L-3 ≤ floorEnergy r W L := by
  have hl := p.large.1
  have he : chainLoss W L ≤ 1 := by
    have hx : 0 < L := p.large.pos
    refine p.small.trans ((div_le_one (by positivity)).mpr ?_)
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hl 3]
  unfold floorEnergy;linarith [p.base]

lemma step_quality {m j : ℕ} {F : Vec (m+1) → ℝ} (hj : j ≤ W)
    (h : Step L (Mk_val (r+1)) j F) : floorEnergy r W L ≤ power F := by
  refine le_trans ?_ h.quality
  unfold floorEnergy chainLoss
  have hl := width_pos p.large.pos
  linarith [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ W by exact_mod_cast hj) hl.le]

lemma advance {j : ℕ} (hj : j < W) {u : Vec (n+1) → ℝ} (hu : node n r L t R j u) :
    ∃ v,node n r L t R (j+1) v ∧ edge n r W L t R ≤ form u v := by
  obtain ⟨m,hm,F,hf,rfl⟩ := hu
  have hW := p.levels
  have hr := p.active
  cases m with
  | zero => omega
  | succ m =>
    have hmn : (↑(m+2:ℕ):ℝ) ≤ exp L := (Nat.cast_le.mpr (by omega)).trans p.count
    have hq := p.step_quality hj.le hf
    have hd : Mk_val (m+2)-power F ≤ 1/(16*L^3) := by
      unfold floorEnergy at hq
      linarith [p.small,Mk_val_mono (show m+2 ≤ r+1 by omega)]
    obtain ⟨hc,hb,hu,ha⟩ := marginal_alignment hf.toUnitTrial p.large hmn (p.floor.trans hq) hd
    refine ⟨layer (n+1) t R (nextTrial L F),
      ⟨m,by omega,nextTrial L F,hf.advance p.large hu hc hb,rfl⟩,?_⟩
    refine le_trans ?_ (layer_transition hf.toUnitTrial hu p.t_pos p.R_pos p.radius (by omega) ha)
    have hcoef : 0 ≤ 1-2*angleError L := by linarith [p.large.2.2.2.2]
    have hcnt : ((n-r:ℕ):ℝ) ≤ (↑(n+1-(m+1):ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    have hmin : 0 ≤ floorEnergy r W L := by linarith [p.floor,p.large.1]
    have ht := p.t_pos
    have hR := p.R_pos
    unfold edge
    gcongr

theorem path_exists : ∃ f : ℕ → Vec (n+1) → ℝ,
    Path W (R*floorEnergy r W L) (edge n r W L t R) f := by
  obtain ⟨g⟩ := ground_exists r
  have h₀ : node n r L t R 0 (layer (n+1) t R g.raw) :=
    ⟨r,rfl,g.raw,ground_step g L,rfl⟩
  obtain ⟨f,hf,hb⟩ := select_path (b:=fun u v => edge n r W L t R ≤ form u v) h₀
    (fun j hj _ h => p.advance hj h)
  have hr := p.active
  refine ⟨f,?_,?_,?_,?_,hb⟩
  · intro j hj
    obtain ⟨m,_,F,hF,he⟩ := hf j hj
    rw [he];exact layer_good hF.toUnitTrial p.t_pos p.R_pos p.radius
  · intro j hj
    obtain ⟨m,hm,F,hF,he⟩ := hf j hj
    rw [he];exact layer_norm hF.toUnitTrial p.t_pos p.R_pos p.radius (by omega)
  · intro i hi j hj hne x
    obtain ⟨a,ha,F,hF,he⟩ := hf i hi
    obtain ⟨b,hb',G,hG,hg⟩ := hf j hj
    rw [he,hg]
    by_contra! h
    have h₁ := layer_count hF.toRegular p.R_pos h.1
    have h₂ := layer_count hG.toRegular p.R_pos h.2
    omega
  · intro j hj
    obtain ⟨m,hm,F,hF,he⟩ := hf j hj
    rw [he]
    exact (mul_le_mul_of_nonneg_left (p.step_quality hj hF) p.R_pos.le).trans
      (layer_energy hF.toUnitTrial p.t_pos p.R_pos p.radius (by omega))

/-- Finite comparison between neighboring count levels. No
independence or tail estimate is used to fit the radius constraint. -/
theorem lower (hW : 2 ≤ W) :
    R*floorEnergy r W L + 2*edge n r W L t R * (1-5/((W:ℝ)^2+1)) ≤ Mk_val (n+1) := by
  obtain ⟨_,h⟩ := p.path_exists
  exact h.lower hW

end Plan

end
end MaynardTaoAnalytic.Rates
