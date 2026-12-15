module

public import LadderFillRow

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The large-coordinate part of the dressed marginal is carried
without any loss. -/
variable {n j k : ℕ} {a R η d : ℝ} {U : Profile} {φ : ℝ → ℝ}

def dressed (a η : ℝ) (φ : ℝ → ℝ) (n : ℕ) (U : Profile) :=
  fade a η (fill (n+1) a φ U)

lemma dressed_test (hu : Sectors a R U) (hp : Seed a φ) (he : a ≤ η) (n : ℕ) :
    Test (R+(↑(n+1:ℕ):ℝ)*a) (dressed a η φ n U) :=
  fade_test (fill_test hu hp.good hp.positive _) hu.cutoff.le he (hu.cutoff.trans_le he)

lemma scaled_sqrt (A B C : ℝ) (hb : 0 < B) (hc : 0 ≤ C)
    (he : A = C*B) (x : ℝ) :
    √A*(x/√B) = √C*x := by
  rw [he,sqrt_mul hc,mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hb).ne']

lemma dressed_part (hu : Sectors a R U) (hp : Seed a φ) (he : a ≤ η)
    (hj : j ≤ n) (X : Vec j) :
    √(↑(n+1:ℕ):ℝ)*parts a (dressed a η φ n U) j X =
      √(↑(n+1-j:ℕ):ℝ)*gain a η φ*U j X + remove U j X := by
  have hf := dressed_test hu hp he n
  by_cases hx : X ∈ hard j a
  · let e := layout (Nat.add_sub_of_le hj)
    let c := gain a η φ * (U j X/√((n+1).choose j:ℝ)) +
        marginal (U (j+1)) X / √((n+1).choose (j+1):ℝ)
    have hc : 0 ≤ c := add_nonneg (mul_nonneg (gain_pos hp he (hu.cutoff.trans_le he))
      (div_nonneg ((hu.level _).pos _) (sqrt_nonneg _)))
      (div_nonneg ((hu.level _).marg.pos _) (sqrt_nonneg _))
    have h : (∫ Z in soft (n-j) a,dressed a η φ n U (pack e X Z)^2) = c^2 := by
      have h' : (∫ Z in soft (n-j) a,dressed a η φ n U (pack e X Z)^2) =
          ∫ Z in soft (n-j) a,c^2*mult φ Z^2 := by
        refine setIntegral_congr_fun (soft_meas _ _) fun Z hz => ?_
        rw [dressed,fade_pack hu hp e hx hz,mul_pow]
      rw [h',integral_const_mul,mult_unit hp,mul_one]
    rw [parts_eq hf.sym e hx,h,sqrt_sq hc,←mul_assoc,←sqrt_mul (by positivity)]
    unfold c
    rw [mul_add,mul_left_comm _ (gain _ _ _),
      scaled_sqrt _ _ (↑(n-j+1:ℕ):ℝ) (choose_nn (Nat.le_succ_of_le hj)) (by positivity) (binom_soft e),
      scaled_sqrt _ _ (↑(j+1:ℕ):ℝ) (choose_nn (Nat.succ_le_succ hj)) (by positivity) (binom_hard n j),
      show n+1-j=n-j+1 by omega,remove]
    ring
  rw [not_ne_iff.mp (mt parts_big hx),not_ne_iff.mp (mt (hu.big j X) hx),
    not_ne_iff.mp (mt (hu.del.big j X) hx)]
  ring

lemma dressed_le (hu : Sectors a R U) (hp : Seed a φ) (he : a ≤ η)
    (hd : 0 ≤ d) (hj : j ≤ n)
    (hfee : (↑j:ℝ)*a ≤ R → d ≤ √(↑(n+1-j:ℕ):ℝ)*gain a η φ) :
    mass (along d U (remove U) j) ≤ (↑(n+1:ℕ):ℝ)*mass (parts a (dressed a η φ n U) j) := by
  have ht := dressed_test hu hp he n
  have hr : 0 < R+(↑(n+1:ℕ):ℝ)*a :=
    add_pos_of_pos_of_nonneg hu.radius (mul_nonneg (Nat.cast_nonneg _) hu.cutoff.le)
  have hv := parts_sectors ht hu.cutoff hr (fun x hx =>
    (ht.supp x hx).2.trans (le_add_of_nonneg_right (spent_pos a x)))
  have hi := (hu.add hu.del hd).level j
  rw [mass,mass,←integral_const_mul]
  refine integral_mono hi.toFit.square ((hv.level j).toFit.square.const_mul _) ?_
  intro X
  have hc : along d U (remove U) j X ≤
      √(↑(n+1:ℕ):ℝ)*parts a (dressed a η φ n U) j X := by
    rw [dressed_part hu hp he hj,along]
    by_cases hx : U j X = 0
    · rw [hx,mul_zero,mul_zero]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hfee (hu.count hx)) ((hu.level _).pos _)) _
  have hh := pow_le_pow_left₀ (hi.pos X) hc 2
  rwa [mul_pow,sq_sqrt (by positivity)] at hh

theorem dressing (hu : Sectors a R U) (hp : Seed a φ) (he : a ≤ η)
    (hd : 0 ≤ d) (hn : R < (↑(n+1:ℕ):ℝ)*a)
    (hfee : ∀ j ≤ n,(↑j:ℝ)*a ≤ R → d ≤ √(↑(n+1-j:ℕ):ℝ)*gain a η φ) :
    size (along d U (remove U)) ≤
      Mk_val (n+1)*((R+η+(↑(n+1:ℕ):ℝ)*mean a φ)*size U) := by
  have hv : size (along d U (remove U)) ≤
      (↑(n+1:ℕ):ℝ)*mass (dressed a η φ n U) := by
    rw [(hu.add hu.del hd).size_range hn,parts_range (dressed_test hu hp he n) a,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => dressed_le hu hp he hd
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      (hfee j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hh := radius_test (fill_test hu hp.good hp.positive (n+1))
    hu.cutoff.le he (hu.cutoff.trans_le he) hu.radius (fun _ => fill_radius hu)
  refine (hv.trans hh).trans (mul_le_mul_of_nonneg_left ?_ (Mk_val_nonneg _))
  rw [mass_fill hu hp (hn.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ (n+1))) hu.cutoff.le)),add_mul (R+η)]
  exact add_le_add_right (paid_fill hu hp _) _

end
end XorOpenProblems.Ladder
