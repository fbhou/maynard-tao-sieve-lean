module

public import KySlice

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

/-! Exact pointwise cancellation in the new coordinates. Only the
other inserted position is integrated in the line term. -/
variable {n : ℕ} {B x y : ℝ}

def config (x y : ℝ) (Z : Vec (n+2)) :=
  twin (ins x y) (ins y x) (remain x y • Z)

lemma projected_row (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n)) :
    0 < 1-ins x y ∧ (1-ins x y)⁻¹*ins y x = y ∧
      (1-ins x y)⁻¹*remain x y = 1-y := by
  have ht : 0 < 1-ins x y := by
    linarith only [(ins_mem s.short hx hy).2,s.short]
  exact ⟨ht,by rw [←ins_eq s.short hy hx,inv_mul_cancel_left₀ ht.ne'],
    by rw [remain_eq s.short hx hy,inv_mul_cancel_left₀ ht.ne']⟩

lemma remain_symm (x y : ℝ) : remain x y = remain y x := sub_right_comm _ _ _

lemma seed_config (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (u : Wave n) (Z : Vec (n+2)) :
    seed B u (config x y Z) = win B n (ins x y) * pull u y Z := by
  obtain ⟨_,h₁,h₂⟩ := projected_row s hx hy
  rw [config,seed_two,h₁,smul_smul,h₂,pull_at s u hy]
  rfl

lemma other_config (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (u : Wave n) (Z : Vec (n+2)) :
    place B u (penult n) (config x y Z) = win B n (ins y x) * pull u x Z := by
  rw [place,←show last n = Fin.last (n+3) from rfl,config,swap_two,remain_symm x y]
  exact seed_config s hy hx u Z

lemma projected_line (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (v : Wave n) {Z : Vec (n+2)} (hZ : Z ∈ simplex (n+2)) :
    line (last n) (place B v (penult n)) (config x y Z) =
      win B n (ins y x) * ((1-ins y x)*
        ((v.lam-(1-x)*mid n)*pull v x Z+(1-x)*D (mid n) (pull v x) Z)) := by
  obtain ⟨hp,_,h₂⟩ := projected_row s hy hx
  rw [config,swap_marginal _ _ _ _ _ hp,smul_smul,remain_symm x y,h₂,
    normalized_equation s v hx hZ]

def mixed (u v : Wave n) (x y : ℝ) :=
  (1-ins x y)*u.lost+(1-ins y x)*v.lost

lemma adjusted_config (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hy : y ∈ Icc 0 (width B n))
    (u v : Wave n) {Z : Vec (n+2)} (hz : Z ∈ simplex (n+2)) :
    adjust u (place B v (penult n)) (config x y Z) =
      win B n (ins y x) * (mixed u v x y * pull v x Z -
      remain x y * D (mid n) (pull v x) Z) := by
  have ht : config x y Z (last n) = ins x y := put_zero _ _
  have hv : ins x y ∈ Icc (0:ℝ) 1 :=
    ⟨(ins_mem s.short hx hy).1,by linarith only [(ins_mem s.short hx hy).2,s.short]⟩
  rw [adjust,other_config s hx hy,projected_line s hx hy v hz,rate,ht,clip_eq hv,
    mixed,Wave.lost,Wave.lost]
  have he : 1+remain x y = (1-ins x y)+(1-ins y x) := by unfold remain;ring
  have hr := remain_alt s.short hx hy
  have ho := congrArg (fun z => win B n (ins y x)*pull v x Z*mid n*z) he
  rw [hr] at ho ⊢
  linarith only [ho]

end
end XorOpenProblems.Ky
