module

public import MaynardTaoAnalytic.ChannelDiagonal

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The interaction kernel. Its symmetric formula has two mixed
moments, a triangular integral and a single integral. The alternative
formula is useful for errors vanishing at the lower endpoint. -/
open Relative Set

def together (q : Binary) (s t : ℝ) :=
  wedge (1-s-t) (fun y z => channel q s y z*channel q t y z)
def corner (q : Binary) (s t : ℝ) :=
  wedge (1-s-t) (fun y z => channel q s y z*channel q t s z)
def shared (q : Binary) (s t : ℝ) :=
  wedge (1-s-t) (fun z u => channel q s t z*channel q t s u)
def single (m : ℝ) (q : Binary) (s t : ℝ) :=
  ∫ z in Icc 0 (1-s-t),(m-(1-s-t-z))*channel q s t z*channel q t s z
def recoil (m : ℝ) (q : Binary) (s t : ℝ) :=
  ∫ z in Icc 0 (1-s-t),channel q s t z*flux m q t s z

def kernel (m : ℝ) (q : Binary) (s t : ℝ) :=
  together q s t+2*(corner q s t-recoil m q s t)

variable {q : Binary}

lemma kernel_reg (hq : R2 q) (m : ℝ) : R2 (kernel m q) := by
  intro α _ s t hs ht
  have hl := ((BFn.const 1).sub hs).sub ht
  have hh : BFn (fun a => together q (s a) (t a)) := by
    unfold together
    refine bWedge hl (fun hy hz => ?_)
    exact (channel_reg hq ((hs.comp measurable_fst).comp measurable_fst) hy hz).mul
      (channel_reg hq ((ht.comp measurable_fst).comp measurable_fst) hy hz)
  have hi : BFn (fun a => corner q (s a) (t a)) := by
    unfold corner
    refine bWedge hl (fun hy hz => ?_)
    have ha : BFn (fun v : (α × ℝ) × ℝ => s v.1.1) := hs.comp (measurable_fst.comp measurable_fst)
    exact (channel_reg hq ha hy hz).mul
      (channel_reg hq ((ht.comp measurable_fst).comp measurable_fst) ha hz)
  have hj : BFn (fun a => recoil m q (s a) (t a)) := by
    unfold recoil
    refine bMoving hl fun hz => ?_
    exact (channel_reg hq (hs.comp measurable_fst) (ht.comp measurable_fst) hz).mul
      (flux_reg hq m (ht.comp measurable_fst) (hs.comp measurable_fst) hz)
  exact hh.add ((BFn.const _).mul (hi.sub hj))

lemma short_section (hq : R2 q) (t y : ℝ) : R1 (short q t y) :=
  fun hz => short_reg hq (BFn.const _) (BFn.const _) hz

lemma channel_line (hq : R2 q) (t y : ℝ) : R1 (channel q t y) :=
  fun hz => channel_reg hq (BFn.const _) (BFn.const _) hz

lemma mixed_recoil (hq : R2 q) (hs : ∀ x y,q x y=q y x) (s t : ℝ) :
    (∫ z in Icc 0 (1-s-t),channel q s t z*short q t z s) = corner q t s := by
  have hh : R2 (fun a b => channel q t a b*channel q s t b) :=
    fun ha hb => (section_reg hq t ha hb).mul (channel_line hq s t hb)
  rw [corner,wedge_swap hh,sub_right_comm (1:ℝ) t s]
  refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
  rw [short,← integral_const_mul,show 1-t-z-s=1-s-t-z by ring]
  exact setIntegral_congr_fun measurableSet_Icc fun u _ => by rw [channel_flip hs t z u,mul_comm]

lemma shared_recoil (q : Binary) (s t : ℝ) :
    (∫ z in Icc 0 (1-s-t),channel q s t z*short q t s z) = shared q s t := by
  refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
  rw [short,← integral_const_mul,sub_right_comm (1:ℝ) t s]

lemma recoil_eq (hq : R2 q) (hs : ∀ x y,q x y=q y x) (m s t : ℝ) :
    recoil m q s t = single m q s t - (shared q s t + corner q t s) := by
  have ha : R1 (fun z => (m-(1-s-t-z))*channel q s t z*channel q t s z) :=
    fun hz => (((BFn.const _).sub ((BFn.const _).sub hz)).mul (channel_line hq s t hz)).mul
      (channel_line hq t s hz)
  have hb : R1 (fun z => channel q s t z*short q t s z) :=
    fun hz => (channel_line hq s t hz).mul (short_section hq t s hz)
  have hc : R1 (fun z => channel q s t z*short q t z s) :=
    fun hz => (channel_line hq s t hz).mul (short_reg hq (BFn.const _) hz (BFn.const _))
  have hh : R1 (fun z => channel q s t z*short q t s z+channel q s t z*short q t z s) :=
    fun hz => (hb hz).add (hc hz)
  rw [← mixed_recoil hq hs s t,← shared_recoil q s t,single,
    ← integral_add (hb.int _ _) (hc.int _ _),← integral_sub (ha.int _ _) (hh.int _ _)]
  exact setIntegral_congr_fun measurableSet_Icc fun z _ => by
    rw [flux,sub_right_comm (1:ℝ) t s];ring

lemma kernel_formula (hq : R2 q) (hs : ∀ x y,q x y=q y x) (m s t : ℝ) :
    kernel m q s t =
      together q s t+2*(corner q s t+corner q t s+shared q s t-single m q s t) := by
  rw [kernel,recoil_eq hq hs];ring

theorem kernel_symmetric (hq : R2 q) (hs : ∀ x y,q x y=q y x) (m s t : ℝ) :
    kernel m q s t=kernel m q t s := by
  have hj : together q s t=together q t s := by
    rw [together,together,sub_right_comm (1:ℝ) t s]
    exact wedge_congr fun _ _ _ _ _ => mul_comm _ _
  have hu : shared q s t=shared q t s := by
    have hh : R2 (fun z u => channel q s t z*channel q t s u) :=
      fun hz hw => (channel_line hq s t hz).mul (channel_line hq t s hw)
    rw [shared,shared,sub_right_comm (1:ℝ) t s,wedge_swap hh]
    exact wedge_congr fun _ _ _ _ _ => mul_comm _ _
  have hv : single m q s t=single m q t s := by
    rw [single,single,sub_right_comm (1:ℝ) t s]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ => mul_right_comm _ _ _
  rw [kernel_formula hq hs,kernel_formula hq hs,hj,hu,hv];ring

lemma kernel_off (m : ℝ) (q : Binary) {s t : ℝ} (h : 1 < s+t) :
    kernel m q s t=0 := by
  have he : 1-s-t < 0 := by linarith
  simp only [kernel,together,corner,recoil,wedge_empty _ he.le,Icc_eq_empty_of_lt he,
    setIntegral_empty,sub_self,mul_zero,add_zero]

end
end MaynardTaoAnalytic.Quartic

