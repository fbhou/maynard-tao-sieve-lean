module

public import MaynardTaoAnalytic.FockCommute

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact comparison of two different creation sites. -/
open Set
variable {n : ℕ} {δ b T : ℝ}

lemma pair_add {f g h : State n} (hf : Good b f) (hg : Good b g) (hh : Good b h) :
    pair f (fun p => g p + h p) = pair f g + pair f h := by
  unfold pair
  simp_rw [mul_add,integral_add (hf.mul hg).int (hf.mul hh).int]

variable (w : Window)

lemma pair_HC {f : State n} {g : State (n+1)}
    (hf : Good b f) (hg : Good (b+1) g) (hd : δ ≤ 1) (i : Fin (n+1)) :
    pair g (H (C w i δ f)) = pair g (K i (C w i δ f)) + pair (H f) (D w i δ g) := by
  rw [H_create,pair_add hg ((C_good w hf i hd).K i) (C_good w hf.H i hd),
    swap_pair g (C w i δ (H f)),create_adjoint w i hf.H hg hd]

lemma pair_RC {f : State n} {g : State (n+1)}
    (hf : Good b f) (hg : Good (b+1) g) (hd : δ ≤ 1) (i : Fin (n+1)) :
    pair g (R (C w i δ f)) = pair g (X i (C w i δ f)) + pair (R f) (D w i δ g) := by
  rw [R_create,pair_add hg ((C_good w hf i hd).X i) (C_good w hf.R i hd),
    swap_pair g (C w i δ (R f)),create_adjoint w i hf.R hg hd]

variable {f : State (n+1)} {g : State (n+2)}

def Top (T : ℝ) (f : State (n+1)) := ∀ g, Good (3+1) g → pair g (H f) = T * pair g (R f)

lemma HC_loss (hf : Good 3 f) (he : Top T f) (hg : Good (3+1) g) (hd : δ ≤ 1)
    (i : Fin (n+2)) :
    pair g (H (C w i δ f)) - T * pair g (R (C w i δ f)) =
      pair g (K i (C w i δ f)) - T * pair g (X i (C w i δ f)) := by
  rw [pair_RC w hf hg hd,pair_HC w hf hg hd,swap_pair (H f),he _ (D_good w hg _ _),swap_pair (R f)]
  ring

lemma pair_CC {u v : State (n+1)} (hu : Good 3 u) (hv : Good 3 v) (hd : δ ≤ 1)
    {i j : Fin (n+2)} {a c : Fin (n+1)} (ha : i.succAbove a = j) (hc : j.succAbove c = i) :
    pair (C w i δ u) (C w j δ v) = pair (D w a δ u) (D w c δ v) := by
  rw [create_adjoint w i hu (C_good w hv _ hd) hd,D_create w ha hc,swap_pair,
    create_adjoint w a (D_good w hv _ _) (hu.mono (show (3:ℝ) ≤ 3+1 by norm_num)) hd,swap_pair]

theorem cross_gain (hf : Good 3 f) (he : Top T f) (hd : δ ≤ 1)
    {i j : Fin (n+2)} {a c : Fin (n+1)} (ha : i.succAbove a = j) (hc : j.succAbove c = i) :
    pair (C w i δ f) (H (C w j δ f)) - T * pair (C w i δ f) (R (C w j δ f)) =
      T * pair (D w a δ f) (R (D w c δ f)) - pair (D w a δ f) (H (D w c δ f)) := by
  have hf' := hf.mono (show (3:ℝ) ≤ 3+1 by norm_num)
  have hh := pair_HC w (D_good w hf c δ) hf' hd a
  have hr := pair_RC w (D_good w hf c δ) hf' hd a
  rw [H_symm hf' (C_good w (D_good w hf c δ) a hd),swap_pair (H f),
    he _ (C_good w (D_good w hf c δ) a hd),K_symm hf' (C_good w (D_good w hf c δ) a hd),
    swap_pair (H (D w c δ f))] at hh
  rw [pair_R,swap_pair (R f),pair_X,swap_pair (R (D w c δ f))] at hr
  rw [HC_loss w hf he (C_good w hf i hd) hd j,
    K_symm (C_good w hf i hd) (C_good w hf j hd) j,pair_X,← ha,K_create,X_create,ha,
    create_adjoint w i (hf.K a) (C_good w hf j hd) hd,create_adjoint w i (hf.X a) (C_good w hf j hd) hd,
    D_create w ha hc]
  rw [hr] at hh
  linarith

theorem cross_radius (hf : Good 3 f) (hd : δ ≤ 1)
    {i j : Fin (n+2)} {a c : Fin (n+1)} (ha : i.succAbove a = j) (hc : j.succAbove c = i) :
    pair (C w i δ f) (R (C w j δ f)) =
      pair (C w i δ f) (X j (C w j δ f)) + pair (X i (C w i δ f)) (C w j δ f) +
      pair (D w a δ f) (R (D w c δ f)) := by
  have hf' := hf.mono (show (3:ℝ) ≤ 3+1 by norm_num)
  have hr := pair_RC w (D_good w hf c δ) hf' hd a
  rw [pair_R,pair_X,swap_pair (R (D w c δ f))] at hr
  rw [pair_R,swap_pair (R (C w i δ f)),pair_RC w hf (C_good w hf j hd) hd i,D_create w ha hc,
    swap_pair (C w j δ f) (X i (C w i δ f)),hr,pair_X j,← ha,X_create,ha,
    create_adjoint w i (hf.X a) (C_good w hf j hd) hd,D_create w ha hc]
  ring

end
end MaynardTaoAnalytic.Fock
