module

public import SignedDilation
public import VaryGap
public import WindowRate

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

/-! Two-by-two Gram identities. We work with adjugates, so the
small determinant never divides a spectral error. -/

structure Block where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Block

def det (G : Block) := G.a*G.c-G.b^2
def act (G : Block) (x y : ℝ) := G.a*x^2 + 2*G.b*x*y + G.c*y^2
def tr (G H : Block) := G.c*H.a - 2*G.b*H.b + G.a*H.c
def iso (G : Block) := 0 < G.a ∧ 0 < G.det
def bottom (G : Block) := min G.a G.c - |G.b|
def top (G : Block) := max G.a G.c + |G.b|
def diff (N : ℝ) (B G : Block) : Block :=
  ⟨N*(B.a-G.a),N*(B.b-G.b),N*(B.c-G.c)⟩

variable {G H K : Block} {x y N : ℝ}

lemma mixed (b x y : ℝ) :
    |2*b*x*y| ≤ |b| *(x^2+y^2) := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := sq_nonneg (|x|-|y|)
  rw [sub_sq,sq_abs,sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg b)]

lemma envelope (G : Block) (x y : ℝ) :
    G.bottom*(x^2+y^2) ≤ G.act x y ∧ G.act x y ≤ G.top*(x^2+y^2) := by
  have he := abs_le.mp (mixed G.b x y)
  unfold bottom top act
  constructor
  · linarith only [he.1,mul_le_mul_of_nonneg_right (min_le_left G.a G.c) (sq_nonneg x),
       mul_le_mul_of_nonneg_right (min_le_right G.a G.c) (sq_nonneg y)]
  linarith only [he.2,mul_le_mul_of_nonneg_right (le_max_left G.a G.c) (sq_nonneg x),
       mul_le_mul_of_nonneg_right (le_max_right G.a G.c) (sq_nonneg y)]

lemma trace_nonneg (hg : G.iso) (h : ∀ x y,0 ≤ H.act x y) : 0 ≤ G.tr H := by
  have ha : 0 ≤ H.a := by simpa [act] using h 1 0
  apply nonneg_of_mul_nonneg_right _ hg.1
  have hd := mul_nonneg hg.2.le ha
  rw [det] at hd
  have hh := h (-G.b) G.a
  unfold tr act at *
  linarith only [hd,hh]

lemma trace_order (hg : G.iso) (h : ∀ x y,H.act x y ≤ K.act x y) : G.tr H ≤ G.tr K := by
  have h₀ : 0 ≤ G.tr ⟨K.a-H.a,K.b-H.b,K.c-H.c⟩ :=
    trace_nonneg hg (by
      intro x y
      have hi := h x y
      dsimp only [act] at hi ⊢
      linarith only [hi])
  dsimp only [tr] at h₀ ⊢
  linarith only [h₀]

lemma tr_self (G : Block) : G.tr G = 2*G.det := by unfold tr det;ring

lemma eval_adj (G : Block) (x y : ℝ) :
    G.act (G.c*x-G.b*y) (G.a*y-G.b*x) = G.det*G.tr ⟨x^2,x*y,y^2⟩ := by
  simp only [act,det,tr];ring

lemma tr_projection (hg : G.iso) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s t,(s*x+t*y)^2 ≤ r*G.act s t) :
    G.tr ⟨x^2,x*y,y^2⟩ ≤ r*G.det := by
  let z := G.tr ⟨x^2,x*y,y^2⟩
  have he : (G.c*x-G.b*y)*x+(G.a*y-G.b*x)*y = z := by simp only [z,tr];ring
  have hh := h (G.c*x-G.b*y) (G.a*y-G.b*x)
  rw [eval_adj,he] at hh
  rcases le_or_gt z 0 with hz|hz
  · exact hz.trans (mul_nonneg hr hg.2.le)
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [←mul_assoc,sq] at hh
  exact hh

lemma diff_tr (B G : Block) (N : ℝ) :
    G.tr (diff N B G) = N*(G.tr B-2*G.det) := by
  simp only [diff,tr,det];ring

lemma compare {B : Block} (hn : 0 < N) (h₀ : 0 < G.bottom)
    (h₁ : 0 ≤ (diff N B G).top) (x y : ℝ) :
    B.act x y ≤ (1+((diff N B G).top/G.bottom)/N)*G.act x y := by
  have hh := (envelope (diff N B G) x y).2
  have hl := (envelope G x y).1
  have he : (diff N B G).act x y = N*(B.act x y-G.act x y) := by
    simp only [diff,act];ring
  rw [he] at hh
  have hu := mul_le_mul_of_nonneg_left hh h₀.le
  have hv := mul_le_mul_of_nonneg_left hl h₁
  field_simp
  linarith only [hu,hv]

end Block

end
end XorOpenProblems.Ky
