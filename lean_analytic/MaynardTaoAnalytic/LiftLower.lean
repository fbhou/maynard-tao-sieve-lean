module

public import MaynardTaoAnalytic.LiftDiagonal

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Interaction with a wave removes the shared-coordinate term.
What remains is exactly the centered kernel already bounded above. -/
open Set Relative

variable {q : Binary} {f : Unary}

lemma wave_joint (hq : Profile q) (s t : ℝ) :
    wedge (1-s-t) (fun y z => channel q s y z*wave q t s y z) =
      kernel (Mk_val 3) q s t+2*recoil (Mk_val 3) q s t := by
  have ha : R2 (fun y z => channel q s y z*channel q t y z) :=
    fun hy hz => (section_reg hq.reg s hy hz).mul (section_reg hq.reg t hy hz)
  have hb : R2 (fun y z => channel q s y z*channel q t s z) :=
    fun hy hz => (section_reg hq.reg s hy hz).mul (channel_line hq.reg t s hz)
  have hc : R2 (fun y z => channel q s y z*channel q t s y) :=
    fun hy hz => (section_reg hq.reg s hy hz).mul (channel_line hq.reg t s hy)
  have hd : R2 (fun y z => channel q s y z*channel q t y z+channel q s y z*channel q t s z) :=
    fun hy hz => (ha hy hz).add (hb hy hz)
  have he : wedge (1-s-t) (fun y z => channel q s y z*channel q t s y) = corner q s t := by
    rw [wedge_swap hc,corner]
    exact wedge_congr fun y z _ _ _ => by rw [channel_flip hq.sym s z y]
  simp only [wave,mul_add]
  rw [wedge_add hd hc,wedge_add ha hb,he,kernel,together,corner]
  ring

lemma wave_row (hq : Profile q) (f : Unary) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    prod3 (liftRow q f) (truncated q t) =
      ∫ s in Icc (0:ℝ) 1,f s*(kernel (Mk_val 3) q s t+2*recoil (Mk_val 3) q s t) := by
  rw [prod3]
  have he : (fun x y z => liftRow q f x y z*truncated q t x y z) =
      cut (1-t) (fun x y z => liftRow q f x y z*wave q t x y z) := by
    funext x y z;unfold truncated cut;split <;> simp
  rw [he,cone_cut _ (sub_le_self 1 ht.1) le_rfl,cone]
  have hz (s : ℝ) (hs : 1-t < s) :
      f s*(kernel (Mk_val 3) q s t+2*recoil (Mk_val 3) q s t)=0 := by
    rw [← wave_joint hq,wedge_empty _ (by linarith),mul_zero]
  rw [keep_self (f:=fun s => f s*(kernel (Mk_val 3) q s t+2*recoil (Mk_val 3) q s t))
    (sub_le_self _ ht.1) hz]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [← wave_joint hq,sub_right_comm (1:ℝ) t s,← wedge_scale]
  exact wedge_congr fun _ _ _ _ _ => by unfold liftRow;ring

lemma pairing_exchange {K : Binary} (hk : R2 K) (hf : R1 f) :
    (∫ t in Icc (0:ℝ) 1,f t*(∫ s in Icc (0:ℝ) 1,f s*K s t)) = pairing K f := by
  have hh : R2 (fun t s => f t*(f s*K s t)) :=
    fun ht hs => (hf ht).mul ((hf hs).mul (hk hs ht))
  simp_rw [← integral_const_mul]
  rw [swap_rect hh]
  exact setIntegral_congr_fun measurableSet_Icc fun s _ =>
    setIntegral_congr_fun measurableSet_Icc fun t _ => by ring

lemma pairing_add {K J : Binary} (hk : R2 K) (hj : R2 J) (hf : R1 f) :
    pairing (fun s t => K s t+2*J s t) f=pairing K f+2*pairing J f := by
  have he : (fun s t => K s t+2*J s t) = (fun s t => K s t-(-2)*J s t) := by
    funext s t;ring
  have hg : R2 (fun s t => (-2)*J s t) := fun hs ht => (BFn.const _).mul (hj hs ht)
  rw [he,pairing_sub hk hg hf]
  simp only [pairing,sheet,mul_assoc,integral_const_mul]
  ring

theorem lifted_sweep (hq : Profile q) (hf : R1 f) :
    prod3 (liftSum q f) (sweep (truncated q) f) =
      3*(pairing (kernel (Mk_val 3) q) f+2*pairing (recoil (Mk_val 3) q) f) := by
  have hk : R2 (kernel (Mk_val 3) q) := fun hx hy => kernel_reg hq.reg _ hx hy
  have hj : R2 (recoil (Mk_val 3) q) := fun hx hy => mixed_regular _ hq.reg hx hy
  have ha : R2 (fun s t => kernel (Mk_val 3) q s t+2*recoil (Mk_val 3) q s t) :=
    fun hs ht => (hk hs ht).add ((BFn.const _).mul (hj hs ht))
  rw [sweep_pair (v:=truncated q) (truncated_reg hq.reg) hf (liftSum_reg hq.reg hf),
    ← pairing_add hk hj hf,← pairing_exchange ha hf,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  rw [prod3_comm,liftSum,prod_turns (truncated_sym hq _) (liftRow_reg hq.reg hf),prod3_comm,
    wave_row hq f ht];ring

theorem lifted_identity (hq : Profile q) (hf : R1 f) :
    deficit (liftSum q f) (liftSum q f) =
      3*(mainForm q f-pairing (kernel (Mk_val 3) q) f) := by
  have hh : R3 (liftSum q f) := (liftSym hq.reg hq.sym hf).reg
  have ht : R3 (turns (flow q f)) := (flow_row hq hf).sym.reg
  have hw : R3 (sweep (truncated q) f) :=
    fun hx hy hz => sweep_reg (v:=truncated q) (truncated_reg hq.reg) hf hx hy hz
  have he : prod3 (liftSum q f) (boundaryOp (liftSum q f)) =
      prod3 (liftSum q f) (turns (flow q f)-sweep (truncated q) f) :=
    prod3_unique _ fun _ _ _ h => lift_action hq hf h
  rw [deficit,he,prod3_sub hh ht hw,lifted_flow hq hf,lifted_sweep hq hf];ring

theorem Profile.lift_lower (hq : Profile q) (hf : R1 f) (hc : cancel f=0) :
    9/4*length1 f^2 ≤ deficit (liftSum q f) (liftSum q f) := by
  rw [lifted_identity hq hf,length1_sq]
  linarith only [main_lower hq hf,(abs_le.mp (hq.pair_bound hf hc)).2,work_nn f]

end
end MaynardTaoAnalytic.Quartic

