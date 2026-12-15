module

public import KyPair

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

/-! The neighboring tests. The positive correction records the
inserted coordinate on the diagonal. We keep its sign at matrix level. -/
variable {n : ℕ}

def dim (n : ℕ) := (↑(n+3:ℕ):ℝ)
def mid (n : ℕ) := Mk_val (n+3)
def leftCost (n : ℕ) := 2*(mid n-Mk_val (n+2))+gap n
def rightCost (n : ℕ) := 2*(mid n-Mk_val (n+4))+gap (n+2)
def bend (n : ℕ) := dim n^2*(leftCost n+rightCost n-2*gap (n+1))

lemma dim_pos (n : ℕ) : 0 < dim n := by unfold dim;positivity

structure Tests (n : ℕ) where
  x : L2Simplex (n+4)
  y : L2Simplex (n+4)
  f : L2Simplex (n+2)
  k : L2Simplex (n+2)
  P : Block

namespace Tests
def G (s : Tests n) := gram s.f s.k
def B (s : Tests n) := gram s.x s.y
def up (s : Tests n) := law (mid n) s.x s.y
def down (s : Tests n) := law (mid n) s.f s.k
def K (s : Tests n) := Block.diff (dim n) s.B s.G
def Q (s : Tests n) := s.K.top/s.G.bottom

def total (s : Tests n) : Block :=
  ⟨s.up.a+s.down.a+s.P.a,s.up.b+s.down.b+s.P.b,s.up.c+s.down.c+s.P.c⟩

def admissible (s : Tests n) := s.G.iso ∧ 0 < s.G.bottom ∧ 0 ≤ s.K.top

def estimates (s : Tests n) (ρ e : ℝ) :=
  (∀ x y,0 ≤ s.P.act x y) ∧
  dim n^2*s.total.a ≤ 1/2-ρ+e ∧
  dim n^2*(s.total.c-2*gap (n+1)*s.G.c) ≤ 1/2-ρ+dim n*gap (n+1)*ρ+e ∧
  |dim n^2*(s.total.b-gap (n+1)*s.G.b)| ≤ e

def traceError (s : Tests n) (e : ℝ) := e*(s.G.a+s.G.c+2*|s.G.b|)

variable {s : Tests n} {ρ e : ℝ}

lemma trace_upper (ha : s.G.iso) (he : s.estimates ρ e) :
    dim n^2*(s.G.tr s.up+s.G.tr s.down-2*gap (n+1)*s.G.det) ≤
      s.G.a*(dim n*gap (n+1))*ρ+(1/2-ρ)*(s.G.a+s.G.c)+s.traceError e := by
  obtain ⟨hp,h₁,h₂,h₃⟩ := he
  have hc : 0 ≤ s.G.c := by
    have h := gram_nn s.f s.k 0 1
    simpa [G,Block.act] using h
  have hx := mul_le_mul_of_nonneg_left h₃ (abs_nonneg s.G.b)
  rw [←abs_mul] at hx
  have h₄ := (abs_le.mp hx).1
  have ht : s.G.tr s.total = s.G.tr s.up+s.G.tr s.down+s.G.tr s.P := by
    simp only [Block.tr,total];ring
  have hu : s.G.tr s.up+s.G.tr s.down ≤ s.G.tr s.total := by
    rw [ht]
    exact le_add_of_nonneg_right (Block.trace_nonneg ha hp)
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub hu (le_refl _)) (sq_nonneg (dim n))) ?_
  rw [Block.tr,Block.det,traceError]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ ha.1.le,h₄]

lemma plus_lower (ha : s.admissible) :
    s.G.det*rightCost n + ((mid n-Mk_val (n+4))*s.G.tr s.K +
        gap (n+2)*(s.G.tr s.K-s.Q*s.G.det))/dim n ≤ s.G.tr s.up := by
  have hn := dim_pos n
  have hq : 0 ≤ s.Q := div_nonneg ha.2.2 ha.2.1.le
  have hh := ky_lower ha.1 (by positivity : 0 ≤ 1 + s.Q/dim n)
    (f:=s.x) (k:=s.y) (fun x y => Block.compare hn ha.2.1 ha.2.2 x y) (mid n)
  refine le_trans (le_of_eq ?_) hh
  rw [rightCost,K,Block.diff_tr,B]
  field_simp
  ring

lemma trace_lower (ha : s.admissible) :
    s.G.det*bend n + (dim n*(mid n-Mk_val (n+4)))*s.G.tr s.K +
       dim n*gap (n+2)*(s.G.tr s.K-s.Q*s.G.det) ≤
       dim n^2*(s.G.tr s.up+s.G.tr s.down-2*gap (n+1)*s.G.det) := by
  have hlo : s.G.det*leftCost n ≤ s.G.tr s.down :=
    ky_same (f:=s.f) (k:=s.k) ha.1 (mid n)
  have hhi := plus_lower ha
  have hn := dim_pos n
  rw [← le_sub_iff_add_le',div_le_iff₀ hn] at hhi
  unfold bend
  linarith only [mul_le_mul_of_nonneg_left hlo (sq_nonneg (dim n)),
    mul_le_mul_of_nonneg_left hhi hn.le]

end Tests

end
end XorOpenProblems.Ky
