module

public import MaynardTaoAnalytic.BoundaryForm

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact action on a sum of the three channels. -/
open Set Relative

def flow (q : Binary) (f : Unary) (x y z : ℝ) := f x*flux (Mk_val 3) q x y z
def intake (q : Binary) (f : Unary) (x y z : ℝ) :=
  ∫ t in Icc (0:ℝ) (1-x-y-z),f t*channel q t y z

variable {q : Binary} {f : Unary} {x y z : ℝ}

lemma flow_reg (hq : R2 q) (hf : R1 f) : R3 (flow q f) :=
  fun hx hy hz => (hf hx).mul (flux_reg hq _ hx hy hz)
lemma flow_row (hq : Profile q) (hf : R1 f) : RowSym (flow q f) :=
  ⟨flow_reg hq.reg hf,fun x y z => by unfold flow;rw [flux_flip hq.sym _ x y z]⟩

lemma intake_reg (hq : R2 q) (hf : R1 f) (x y : ℝ) :
    R1 (fun t => f t*channel q t x y) :=
  fun ht => (hf ht).mul (channel_reg hq ht (BFn.const _) (BFn.const _))

lemma front_lift (hq : Profile q) (hf : R1 f) (x y z : ℝ) :
    front (liftSum q f) x y z = intake q f x y z+f y*short q y z x+f z*short q z y x := by
  let L := 1-x-y-z
  have h₁ : IntegrableOn (fun t => f t*channel q t y z) (Icc 0 L) :=
    R1.int (f:=fun t => f t*channel q t y z) (intake_reg hq.reg hf y z) _ _
  have hi (a b) : IntegrableOn (fun t => f a*channel q a b t) (Icc 0 L) :=
    (R1.int (f:=channel q a b) (channel_line hq.reg a b) _ _).const_mul _
  have hh : IntegrableOn (fun t => f t*channel q t y z + f y*channel q y z t) (Icc 0 L) :=
    h₁.add (hi y z)
  have he (t : ℝ) : liftSum q f t y z =
      f t*channel q t y z+f y*channel q y z t+f z*channel q z y t := by
    unfold liftSum turns liftRow;rw [channel_flip hq.sym z t y]
  unfold front
  simp_rw [he]
  change (∫ t in Icc 0 L,_) = _
  rw [integral_add hh (hi z y),integral_add h₁ (hi y z),integral_const_mul,integral_const_mul]
  unfold short L intake
  rw [show 1-y-z-x=1-x-y-z by ring,show 1-z-y-x=1-x-y-z by ring]

lemma turns_intake (hq : Profile q) (hf : R1 f) (h : solid x y z) :
    turns (intake q f) x y z = sweep (truncated q) f x y z := by
  let L := 1-x-y-z
  have hl : L ≤ 1 := h.len_le.trans (sub_le_self _ h.1)
  have he : sweep (truncated q) f x y z = ∫ t in Icc 0 L,f t*wave q t x y z := by
    rw [sweep,← cut_upper _ hl]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    have ht : (x+y+z ≤ 1-t) ↔ t ≤ L := by unfold L;constructor <;> intro hh <;> linarith
    simp only [truncated,ht,mul_ite,mul_zero]
  rw [he]
  have hi (a b) : IntegrableOn (fun t => f t*channel q t a b) (Icc 0 L) :=
    R1.int (f:=fun t => f t*channel q t a b) (intake_reg hq.reg hf a b) _ _
  have hh : IntegrableOn (fun t => f t*channel q t y z+f t*channel q t x z) (Icc 0 L) :=
    (hi y z).add (hi x z)
  simp only [wave,mul_add]
  rw [integral_add hh (hi x y),integral_add (hi y z) (hi x z)]
  unfold turns intake L
  rw [show 1-y-z-x=1-x-y-z by ring,show 1-z-x-y=1-x-y-z by ring]
  simp_rw [channel_flip hq.sym _ z x]

theorem lift_action (hq : Profile q) (hf : R1 f) (h : solid x y z) :
    boundaryOp (liftSum q f) x y z =
      turns (flow q f) x y z - sweep (truncated q) f x y z := by
  rw [← turns_intake hq hf h]
  simp only [boundaryOp,Pi.sub_apply,mult3,turns,front_lift hq hf,flow,flux]
  unfold liftSum turns liftRow
  ring

end
end MaynardTaoAnalytic.Quartic

