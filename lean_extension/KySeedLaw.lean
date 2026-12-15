module

public import KyPositions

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

/-! On the unit simplex all old directions act exactly by the old
eigenvalue times the remaining radius. -/
variable {n j : ℕ} {B : ℝ}

lemma op_full (u : Wave n) {X : Vec (n+3)} (hx : X ∈ simplex (n+3)) :
    op u.raw X = u.lam*u.raw X := by
  have h : A_u_C (units (n+3)) u.f = u.lam • u.f := by
    apply toL2_injective
    rw [toL2_A_u_C,u.above.eigen,map_smul]
  let Y : simplex (n+3) := ⟨X,hx⟩
  have hh := DFunLike.congr_fun h Y
  rw [units_apply] at hh
  simp_rw [line_formula] at hh
  rw [op,Wave.raw,extSimplex_of_mem _ hx]
  exact hh

lemma op_one (i : Fin (j+1)) (F : Vec (j+1) → ℝ) (x : ℝ) (Y : Vec j) :
    op F (i.insertNth x Y) =
      line i F (i.insertNth x Y) + op (slice i F x) Y := by
  rw [op,Fin.sum_univ_succAbove _ i,op]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (line_insert k x Y).symm

lemma op_rescale (r w : ℝ) (hr : 0 < r) (F : Vec j → ℝ) (Y : Vec j) :
    op (fun X => w*F (r⁻¹ • X)) Y = w*r*op F (r⁻¹ • Y) := by
  have h := op_scale (inv_pos.mpr hr) F Y
  rw [h,←mul_assoc,mul_assoc w r, mul_inv_cancel₀ hr.ne',mul_one]
  unfold op rescaled line
  simp only [integral_const_mul,Finset.mul_sum]

lemma seed_old (s : Large B n) (u : Wave n) {x : ℝ} {Y : Vec (n+3)}
    (hx : (Fin.last _).insertNth x Y ∈ simplex (n+4)) :
    op (seedRow B u x) Y = (1-x)*u.lam*seedRow B u x Y := by
  by_cases h : win B n x = 0
  · simp [op,seedRow,line,h]
  have hh := win_cut s h
  have hp : 0 < 1-x := by linarith only [s.short,hh.2]
  have hy := (mem_simplex_insertNth _ _ _).mp hx
  have hv : (1-x)⁻¹ • Y ∈ simplex (n+3) := by
    apply (mem_scaledSimplex_smul hp _).mp
    rw [smul_inv_smul₀ hp.ne']
    exact ⟨hy.1.1,by linarith only [hy.2.2]⟩
  unfold seedRow
  rw [op_rescale _ _ hp,op_full u hv]
  ring

lemma seed_law (s : Large B n) (u : Wave n) {X : Vec (n+4)} (hx : X ∈ simplex (n+4)) :
    D (mid n) (seed B u) X = (u.lost+u.lam*X (last n))*seed B u X -
      line (last n) (seed B u) X := by
  let i := Fin.last (n+3)
  let Y := i.removeNth (α:=fun _ => ℝ) X
  let x := X i
  have he : i.insertNth x Y = X := Fin.insertNth_self_removeNth _ _
  have h := seed_old s u (Y:=Y) (x:=x) (he.symm ▸ hx)
  have hd : op (seed B u) X = line (last n) (seed B u) X + (1-x)*u.lam*seed B u X := by
    have hj := op_one i (seed B u) x Y
    change op (seed B u) (i.insertNth x Y) = _ + op (row (seed B u) x) Y at hj
    rw [seed_row,h,he] at hj
    have hv : seedRow B u x Y = seed B u X := (seed_at u B x Y).symm.trans (congrArg _ he)
    rw [hv] at hj
    exact hj
  rw [D,hd,Wave.lost]
  change _-(_+(1-x)*_ * _) = (_+u.lam*x)*_ - _
  ring

end
end XorOpenProblems.Ky
