module

public import KyReplace

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrated error bounds in the two neighboring forms. -/
variable {n : ℕ} {B M : ℝ} {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

lemma substitute_kernel (s : Large B n) (h : Close B n F)
    (hG : Grid (width B n) G) (hf : BFn f) (hg : BFn g)
    (hu : (∫ x in Icc 0 (width B n),f x) ≤ M)
    (hv : (∫ x in Icc 0 (width B n),g x) ≤ M)
    (he : ∀ x y,|G x y| ≤ (f y+g x)/2) :
    |squareInt (width B n) (fun x y => F x y*G x y)-
     squareInt (width B n) (fun x y => product B n x y*G x y)| ≤
      cost B * width B n * M := by
  have hp : Grid (width B n) (product B n) := Grid.global (product_bfn s) _
  have h₀ := cost_positive s.base
  rw [←(h.toGrid.mul hG).difference (hp.mul hG)]
  have hd := Grid.dom ((h.toGrid.mul hG).sub (hp.mul hG))
    ((Grid.const (cost B/2) _).mul (two_grid hf hg _)) (by
      intro x hx y hy
      rw [←sub_mul,abs_mul]
      exact (mul_le_mul (h.tight _ hx _ hy) (he x y) (abs_nonneg _) h₀.le).trans_eq (by ring))
  rw [scale_square,total_square s.pos.le hf hg] at hd
  have hs := mul_le_mul_of_nonneg_left (add_le_add hu hv) (mul_nonneg h₀.le s.pos.le)
  exact hd.trans (by linarith only [hs])

def massKernel (B : ℝ) (F : ℝ → ℝ → ℝ) (u v : Wave n) :=
  squareInt (width B n) (fun x y => F x y*pair0 u v x y)

def formKernel (B : ℝ) (F : ℝ → ℝ → ℝ) (u v : Wave n) :=
  squareInt (width B n) (fun x y => F x y*pair1 u v x y)

lemma mass_bfn (u : Wave n) : BFn (fun t => mass (pull u t)) := by
  have h := ((pull_plane u).dot2 (pull_plane u)).comp (u:=fun x : ℝ => (x,x))
    (measurable_id.prodMk measurable_id)
  simpa only [dot_self] using h

lemma mass_kernel (s : Large B n) (h : Close B n F) (u v : Wave n) :
    |massKernel B F u v-⟪smaller B u,smaller B v⟫| ≤ cost B*width B n*2 := by
  rw [smaller_dot s,massKernel]
  apply substitute_kernel s h (Grid.global (pair0_bfn u v) _) (mass_bfn u) (mass_bfn v)
    (pull_mass u s) (pull_mass v s)
  intro x y
  refine (vector_cs ((pull_plane u).fit y) ((pull_plane v).fit x)).trans ?_
  have he := sq_nonneg (√(mass (pull u y))-√(mass (pull v x)))
  rw [sub_sq,sq_sqrt (mass_pos _),sq_sqrt (mass_pos _)] at he
  linarith only [he]

lemma form_kernel (s : Large B n) (h : Close B n F) (u v : Wave n) :
    |formKernel B F u v-formVal (mid n) (smaller B u) (smaller B v)| ≤
      cost B*width B n*((4*B+2)/dim n) := by
  rw [smaller_form s,formKernel]
  apply substitute_kernel s h (Grid.global (pair1_bfn u v) _) (fee_bdd u) (fee_bdd v)
    (fee_int s u) (fee_int s v)
  exact fun x y => energy_cs (T:=mid n) (Mk_val_mono (Nat.le_succ _))
    ((pull_plane u).fit y) ((pull_plane v).fit x)

end
end XorOpenProblems.Ky
