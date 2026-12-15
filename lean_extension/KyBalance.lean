module

public import KySeedLaw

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

/-! Move the marginal in the inserted position to the other test. -/
variable {j n : ℕ} {B : ℝ}

lemma line_dot {F G : Vec (j+1) → ℝ} (hf : Fit 1 F) (hg : Fit 1 G) :
    dot F (line (Fin.last j) G) = dot (marginal F) (marginal G) := by
  let i := Fin.last j
  have hi := hf.prod (hg.line_bdd i)
  rw [dot,slice_integral i hi,integral_integral_swap (slice_integrable i hi),dot]
  apply integral_congr_ae
  filter_upwards with Y
  unfold i
  simp only [line_last,integral_mul_const]
  rfl

def clip (x : ℝ) := min (max x 0) 1
lemma clip_bdd : BFn clip := by
  refine ⟨by unfold clip;fun_prop,1,zero_le_one,fun x => ?_⟩
  rw [abs_of_nonneg (by unfold clip;positivity)]
  exact min_le_right _ _

lemma clip_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clip x = x := by
  rw [clip,max_eq_left hx.1,min_eq_left hx.2]

def rate (u : Wave n) (X : Vec (n+4)) := u.lost+u.lam*clip (X (last n))
def adjust (u : Wave n) (G : Vec (n+4) → ℝ) (X : Vec (n+4)) :=
  rate u X * G X - line (last n) G X

lemma rate_bdd (u : Wave n) : BFn (rate u) :=
  (BFn.const u.lost).add ((BFn.const u.lam).mul (clip_bdd.comp
    (u:=fun X : Vec (n+4) => X (last n)) (measurable_pi_apply (last n))))

lemma adjust_bdd (u : Wave n) {G : Vec (n+4) → ℝ} (hg : Fit 1 G) : BFn (adjust u G) :=
  ((rate_bdd u).mul hg.toBFn).sub (hg.line_bdd _)

lemma adjust_dot {F G : Vec (n+4) → ℝ} (hf : Fit 1 F) (hg : Fit 1 G) (u : Wave n) :
    dot F (adjust u G) = dot F (fun X => rate u X * G X) -
      dot (marginal F) (marginal G) := by
  rw [←line_dot hf hg,dot,dot,dot,←integral_sub (hf.prod ((rate_bdd u).mul hg.toBFn))
    (hf.prod (hg.line_bdd _))]
  simp only [adjust,last,mul_sub]

lemma seed_balance (s : Large B n) (u : Wave n) {G : Vec (n+4) → ℝ} (hg : Fit 1 G) :
    E (mid n) (seed B u) G = dot (seed B u) (adjust u G) := by
  have hf := seed_fit s u
  have h : E (mid n) G (seed B u) = dot G (adjust u (seed B u)) := by
    apply integral_congr_ae
    filter_upwards with X
    by_cases hx : G X = 0
    · rw [hx,zero_mul,zero_mul]
    have hv := hg.supp X hx
    rw [seed_law s u hv,adjust,rate,clip_eq (simplex_subset_unitCube _ hv _ trivial)]
  rw [E_sym _ hf hg,h,adjust_dot hg hf,adjust_dot hf hg,dot_comm (marginal G)]
  congr 1
  apply integral_congr_ae
  filter_upwards with X
  ring

lemma seed_vector (B : ℝ) (u : Wave n) :
    atPos B u (last n) = vector (seed B u) := by rw [atPos,last,place_last]

def penalty (B : ℝ) (u : Wave n) := vector (marginal (seed B u))

lemma penalty_pair (s : Large B n) (u v : Wave n) :
    ⟪penalty B u,penalty B v⟫ = dot (marginal (seed B u)) (marginal (seed B v)) :=
  vector_dot (seed_fit s u).marg (seed_fit s v).marg

end
end XorOpenProblems.Ky
