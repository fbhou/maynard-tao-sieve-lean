module

public import MaynardTaoAnalytic.SectionShell

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform error at the two ends of a mixed integral. The
unscaled section depends affinely on its first coordinate. -/
open Set Relative

def jointDefect (q : Binary) (s t y z : ℝ) :=
  channel q s y z*(channel q t y z+2*channel q t s z) -
  channel small s y z*(channel small t y z+2*channel small t s z)

def jointError (q : Binary) (s t : ℝ) := wedge (1-s-t) (jointDefect q s t)

variable {q : Binary} {s t y z : ℝ}

lemma joint_reg2 (hq : R2 q) (s t : ℝ) : R2 (jointDefect q s t) := by
  intro α _ y z hy hz
  have hb (q : Binary) (h : R2 q) := (section_reg h s hy hz).mul
    ((section_reg h t hy hz).add ((BFn.const 2).mul (channel_line h t s hz)))
  exact (hb q hq).sub (hb small small_reg)

lemma joint_parts (hq : R2 q) (s t : ℝ) :
    wedge (1-s-t) (fun y z => channel q s y z*(channel q t y z+2*channel q t s z)) =
      together q s t+2*corner q s t := by
  have h₁ : R2 (fun y z => channel q s y z*channel q t y z) :=
    fun hy hz => (section_reg hq s hy hz).mul (section_reg hq t hy hz)
  have h₂ : R2 (fun y z => 2*(channel q s y z*channel q t s z)) :=
    fun hy hz => (BFn.const _).mul ((section_reg hq s hy hz).mul (channel_line hq t s hz))
  rw [together,corner,← wedge_scale,← wedge_add h₁ h₂]
  exact wedge_congr fun _ _ _ _ _ => by ring

lemma joint_identity (hq : R2 q) (s t : ℝ) :
    jointError q s t = together q s t+2*corner q s t -
    (together small s t+2*corner small s t) := by
  have hb (p : Binary) (hr : R2 p) :
      R2 (fun y z => channel p s y z*(channel p t y z+2*channel p t s z)) :=
    fun hy hz => (section_reg hr s hy hz).mul
      ((section_reg hr t hy hz).add ((BFn.const 2).mul (channel_line hr t s hz)))
  exact (wedge_sub (hb q hq) (hb small small_reg) (1-s-t)).trans
    (by rw [joint_parts hq,joint_parts small_reg])

lemma Profile.product_error (hq : Profile q) {a b c d : ℝ} (h : tri a b) (g : tri c d) :
    |q a b*q c d-small a b*small c d| ≤ 14*tol := by
  rw [show q a b*q c d-small a b*small c d =
    (q a b-small a b)*q c d+small a b*(q c d-small c d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hh := mul_le_mul (hq.error h) (hq.bound g) (abs_nonneg _) tol_nn
  have hi := mul_le_mul (small_bound h) (hq.error g) (abs_nonneg _) (by norm_num)
  linarith only [hh,hi]

lemma Profile.joint_base (hq : Profile q) (h : solid s y z) :
    |jointDefect q s 0 y z| ≤ (1-s)*(42*tol) := by
  have he : jointDefect q s 0 y z = (1-s-y-z)*
        ((1-y-z)*(q y z*q y z-small y z*small y z)+
          2*(1-s-z)*(q y z*q s z-small y z*small s z)) := by
    unfold jointDefect channel;ring
  rw [he,abs_mul,abs_of_nonneg h.len]
  refine mul_le_mul h.len_le ?_ (abs_nonneg _) (sub_nonneg.mpr h.first_mem.2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h.yz.base,abs_of_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.xz.base)]
  linarith only [mul_le_mul (rb h.yz) (hq.product_error h.yz h.yz) (abs_nonneg _) zero_le_one,
    mul_le_mul (show 2*(1-s-z) ≤ 2 by linarith [rb h.xz])
      (hq.product_error h.yz h.xz) (abs_nonneg _) (by norm_num)]

lemma Profile.joint_variation (hq : Profile q) (h : solid s y z) (ht : 0 ≤ t) :
    |jointDefect q s t y z-jointDefect q s 0 y z| ≤ (1-s)*t*(42*tol) := by
  have he : jointDefect q s t y z-jointDefect q s 0 y z = -(1-s-y-z)*t*
        ((q y z*q y z-small y z*small y z)+2*(q y z*q s z-small y z*small s z)) := by
    unfold jointDefect channel;ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_nonneg h.len,abs_of_nonneg ht]
  refine mul_le_mul (mul_le_mul_of_nonneg_right h.len_le ht) ?_ (abs_nonneg _)
    (mul_nonneg (sub_nonneg.mpr h.first_mem.2) ht)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [hq.product_error h.yz h.yz,hq.product_error h.yz h.xz]

lemma Profile.joint_zero (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) :
    |jointError q s 0| ≤ 21*(1-s)^2*tol := by
  have hr := sub_nonneg.mpr hs.2
  rw [jointError,sub_zero]
  refine (wedge_short (joint_reg2 hq.reg s 0) hr (C:=(1-s)*(42*tol)) ?_).trans ?_
  · intro y z hy hz hh;exact hq.joint_base ⟨hs.1,hy,hz,by linarith⟩
  linarith only [mul_le_mul_of_nonneg_left (sub_le_self 1 hs.1)
    (mul_nonneg (sq_nonneg (1-s)) tol_nn)]

lemma Profile.joint_change (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    |jointError q s t-jointError q s 0| ≤ 63*(1-s)^2*t*tol := by
  have hr := sub_nonneg.mpr hs.2
  have hu := tol_nn
  rw [jointError,jointError,sub_zero]
  refine (change_wedge (joint_reg2 hq.reg s 0) (joint_reg2 hq.reg s t) hr ht
    (by positivity : 0 ≤ (1-s)*(42*tol)) (by positivity : 0 ≤ (1-s)*t*(42*tol)) ?_ ?_).trans ?_
  · intro y z hy hz hh;exact hq.joint_base ⟨hs.1,hy,hz,by linarith⟩
  · intro y z hy hz hh;exact hq.joint_variation ⟨hs.1,hy,hz,by linarith⟩ ht
  linarith only [mul_le_mul_of_nonneg_left (sub_le_self 1 hs.1)
    (mul_nonneg (sq_nonneg (1-s)) (mul_nonneg ht hu))]

end
end MaynardTaoAnalytic.Quartic

