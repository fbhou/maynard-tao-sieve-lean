module

public import KyGram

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

/-! An elementary variational trace inequality for two vectors in
the same Hilbert space. In particular no inverse square-root map on
a moving pair of eigenspaces is needed. -/
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gram (f k : E) : Block := ⟨⟪f,f⟫,⟪f,k⟫,⟪k,k⟫⟩

lemma gram_act (f k : E) (s t : ℝ) :
    (gram f k).act s t = ‖s • f+t • k‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [Block.act,gram,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm k f]
  ring

lemma gram_nn (f k : E) (s t : ℝ) : 0 ≤ (gram f k).act s t := by
  rw [gram_act];exact sq_nonneg _

lemma projected {u : E} (hu : ‖u‖ = 1) (f k : E) (s t : ℝ) :
    (s*⟪f,u⟫+t*⟪k,u⟫)^2 ≤ (gram f k).act s t := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (s • f+t • k) u) 2
  rw [hu,mul_one,sq_abs,inner_add_left,real_inner_smul_left,real_inner_smul_left] at h
  rwa [gram_act]

end

variable {n : ℕ} {T r : ℝ} {G : Block}

def formVal (T : ℝ) (f k : L2Simplex (n+1)) :=
  T*⟪f,k⟫ - ⟪f,A_u (units _) k⟫

def law (T : ℝ) (f k : L2Simplex (n+1)) : Block :=
  ⟨formVal T f f,formVal T f k,formVal T k k⟩

lemma law_act (T : ℝ) (f k : L2Simplex (n+1)) (s t : ℝ) :
    (law T f k).act s t = formVal T (s • f+t • k) (s • f+t • k) := by
  have he : ⟪k,A_u (units _) f⟫ = ⟪f,A_u (units _) k⟫ := by
    rw [real_inner_comm]
    exact A_u_isSymmetric _ _ _
  simp only [law,Block.act,formVal,map_add,map_smul,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm k f,he]
  ring

lemma ky_lower (hg : G.iso) (hr : 0 ≤ r) {f k : L2Simplex (n+2)}
    (hb : ∀ x y,(gram f k).act x y ≤ r*G.act x y) (T : ℝ) :
    (T-Mk_val (n+2))*G.tr (gram f k) + gap n*(G.tr (gram f k)-r*G.det) ≤
      G.tr (law T f k) := by
  let u := Fhat (units_pos (n+2))
  let x := ⟪f,u⟫
  let y := ⟪k,u⟫
  let B := gram f k
  let P : Block := ⟨x^2,x*y,y^2⟩
  let H : Block :=
    ⟨(T-second n)*B.a-gap n*P.a,(T-second n)*B.b-gap n*P.b,(T-second n)*B.c-gap n*P.c⟩
  have hv : ‖u‖ = 1 := (Fhat_spec _).1
  have hp : G.tr P ≤ r*G.det := Block.tr_projection hg hr
    (fun s t => (projected hv f k s t).trans (hb s t))
  have h : ∀ s t,H.act s t ≤ (law T f k).act s t := by
    intro s t
    let z := s • f+t • k
    have hx : H.act s t = (T-second n)*B.act s t-gap n*⟪z,u⟫^2 := by
      simp only [Block.act,H,P,x,y,z,inner_add_left,real_inner_smul_left]
      ring
    rw [hx,law_act,gram_act,formVal,real_inner_self_eq_norm_sq]
    have hu := previous_upper (units_pos (n+2)) z
    rw [real_inner_comm] at hu
    change (T-second n)*‖z‖^2-gap n*⟪z,u⟫^2 ≤ T*‖z‖^2-⟪z,A_u (units _) z⟫
    linarith only [hu]
  refine le_trans ?_ (Block.trace_order hg h)
  have he : G.tr H = (T-second n)*G.tr B-gap n*G.tr P := by
    simp only [Block.tr,H]
    ring
  rw [he]
  have heq := congrArg (· * G.tr B) (gap_eq n)
  have h₁ := mul_le_mul_of_nonneg_left hp (gap_pos n).le
  change (T-Mk_val (n+2))*G.tr B+gap n*(G.tr B-r*G.det) ≤ _
  linarith only [heq,h₁]

lemma ky_same {f k : L2Simplex (n+2)} (hg : (gram f k).iso) (T : ℝ) :
    (gram f k).det * (2*(T-Mk_val (n+2))+gap n) ≤ (gram f k).tr (law T f k) := by
  have h := ky_lower hg zero_le_one (f:=f) (k:=k) (fun _ _ => by rw [one_mul]) T
  rw [Block.tr_self] at h
  linarith only [h]

end
end XorOpenProblems.Ky
