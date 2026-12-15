module

public import KyNormalized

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

/-! The two exact off-diagonal integrals. The common scale on the
remaining n+2 positions produces the power of the remaining radius. -/
variable {n : ℕ} {x y B : ℝ}

lemma sliced_dot (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (u v : Wave n) :
    jac x y * sliced B u (place B v (penult n)) (ins x y) (ins y x) =
    K B n x y * pair0 u v x y := by
  rw [sliced,scale_integral (remain_pos s.short hx hy),pair0,dot,K]
  change jac x y*(remain x y^(n+2)*∫ Z,seed B u (config x y Z)*
    place B v (penult n) (config x y Z)) = _
  simp_rw [seed_config s hx hy,other_config s hx hy,
    mul_mul_mul_comm (win B n (ins x y)) _ (win B n (ins y x)),integral_const_mul]
  ring

lemma point_balance (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (u v : Wave n) (Z : Vec (n+2)) :
    seed B u (config x y Z) * adjust u (place B v (penult n)) (config x y Z) =
    (win B n (ins x y)*win B n (ins y x)) *
    (mixed u v x y*(pull u y Z*pull v x Z)-
      remain x y*(pull u y Z*D (mid n) (pull v x) Z)) := by
  rw [seed_config s hx hy]
  by_cases hz : Z ∈ simplex (n+2)
  · rw [adjusted_config s hx hy u v hz];ring
  rw [not_ne_iff.mp (mt (((pull_plane u).fit y).supp Z) hz)]
  ring

lemma sliced_form (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (u v : Wave n) :
    jac x y * sliced B u (adjust u (place B v (penult n))) (ins x y) (ins y x) =
    u.lost*((1-ins x y)*K B n x y*pair0 u v x y)+
    v.lost*((1-ins y x)*K B n x y*pair0 u v x y)-
    remain x y*K B n x y*pair1 u v x y := by
  have hf := (pull_plane u).fit y
  have hg := (pull_plane v).fit x
  rw [sliced,scale_integral (remain_pos s.short hx hy)]
  change jac x y*(remain x y^(n+2)*∫ Z,seed B u (config x y Z)*
    adjust u (place B v (penult n)) (config x y Z)) = _
  simp_rw [point_balance s hx hy u v]
  rw [integral_const_mul,integral_sub ((hf.prod hg.toBFn).const_mul _)
    ((E_int (mid n) hf hg).const_mul _),integral_const_mul,integral_const_mul]
  unfold pair0 pair1 K mixed dot E
  ring

lemma crossing_mass (s : Large B n) (u v : Wave n) :
    ⟪atPos B u (last n),atPos B v (penult n)⟫ = massKernel B (K B n) u v := by
  rw [seed_vector,atPos,vector_dot (seed_fit s u) (place_fit s v _),
    twin_integral s u (place_fit s v _).toBFn (swapped_located B v)]
  exact square_congr fun _ hx _ hy => sliced_dot s hx hy u v

lemma crossing_form (s : Large B n) (u v : Wave n) :
    formVal (mid n) (atPos B u (last n)) (atPos B v (penult n)) =
      u.lost * massKernel B (fun x y => (1-ins x y)*K B n x y) u v +
      v.lost * massKernel B (fun x y => (1-ins y x)*K B n x y) u v -
      formKernel B (fun x y => remain x y*K B n x y) u v := by
  have h₀ : Grid (width B n) (pair0 u v) := Grid.global (pair0_bfn u v) _
  have h₁ : Grid (width B n) (pair1 u v) := Grid.global (pair1_bfn u v) _
  have hl := (Grid.const u.lost _).mul ((close_left s).toGrid.mul h₀)
  have hr := (Grid.const v.lost _).mul ((close_right s).toGrid.mul h₀)
  have he := (close_rest s).toGrid.mul h₁
  rw [seed_vector,atPos,vector_energy (seed_fit s u) (place_fit s v _),
    seed_balance s u (place_fit s v _),twin_integral s u
      (adjust_bdd u (place_fit s v _)) (adjusted_located B u v)]
  unfold massKernel formKernel
  rw [←scale_square,←scale_square,←hl.sum hr,←(hl.add hr).difference he]
  exact square_congr fun _ hx _ hy => sliced_form s hx hy u v

end
end XorOpenProblems.Ky
