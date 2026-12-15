module

public import KyResidue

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

/-! Real-space L² comparisons. The radius factor is kept explicit. -/
variable {j n : ℕ} {R S x B : ℝ} {F G H : Vec j → ℝ}

lemma mass_swap (F G : Vec j → ℝ) : mass (F-G) = mass (G-F) := by
  unfold mass
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [Pi.sub_apply];ring)

lemma mass_triangle (hf : Fit R F) (hg : Fit R G) (hh : Fit R H) :
    mass (F-H) ≤ 2*(mass (F-G)+mass (G-H)) := by
  have h₁ := (fit_sub hf hg).square
  have h₂ := (fit_sub hg hh).square
  rw [mass,mass,mass,←integral_add h₁ h₂,←integral_const_mul]
  apply integral_mono (fit_sub hf hh).square ((h₁.add h₂).const_mul _)
  intro X
  simp only [Pi.sub_apply,Pi.add_apply]
  linarith only [sq_nonneg (F X+H X-2*G X)]

lemma dist_bounded (hf : Fit R F) (hg : Fit R G) :
    mass (F-G) ≤ 2*(mass F+mass G) := by
  have h₀ : Fit R (fun _ : Vec j => (0:ℝ)) := ⟨BFn.const _,fun _ h => (h rfl).elim⟩
  simpa only [mass,Pi.sub_apply,sub_zero,zero_sub,neg_sq] using mass_triangle hf h₀ hg

lemma scaled_two (s : Large B n) (hx : x ∈ Icc 0 (width B n)) {F : Vec (n+2) → ℝ} :
    mass (rescaled (1-x) F) ≤ 2*mass F := by
  have hr : 0 < 1-x := by linarith only [hx.2,s.short]
  have hh := (power_range s hx (by omega : n+2≤n+3)).1
  rw [rescaled_mass hr F]
  linarith only [mul_le_mul_of_nonneg_right hh (mass_pos (rescaled (1-x) F))]

lemma scaled_fit_two (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (hf : Fit 1 F) :
    Fit 2 (rescaled (1-x) F) := by
  have hr : 0 < 1-x := by linarith only [hx.2,s.short]
  exact (rescaled_fit hf hr).widen ((div_le_iff₀ hr).mpr (by linarith only [hx.2,s.short]))

lemma last_mass (F G : Vec j → ℝ) (r : ℝ) :
    mass (fun X => r*F X-r*G X) = r^2 * mass (F-G) := by
  simp only [← mul_sub]
  exact mass_scale _ _

lemma leave_last (r t : ℝ) (X : Vec (n+2)) :
    move (Finset.univ.erase (Fin.last (n+2))) r ((Fin.last (n+2)).insertNth t X) =
    (Fin.last (n+2)).insertNth t (r • X) := by
  ext i
  refine (Fin.last (n+2)).succAboveCases ?_ ?_ i
  · simp [Signed.move]
  intro k
  simp only [Signed.move,Finset.mem_erase,Finset.mem_univ,and_true,Fin.insertNth_apply_succAbove,
    Pi.smul_apply,smul_eq_mul,ite_eq_left ((Fin.last (n+2)).succAbove_ne k)]

def shifted (x : ℝ) (u : Wave n) :=
  fun t => rescaled (1-x) (row u.raw t)-row u.raw t

lemma shifted_plane (u : Wave n) (s : Large B n) (hx : x ∈ Icc 0 (width B n)) :
    Plane 2 (shifted x u) := by
  have hr : 0 < 1-x := by linarith only [hx.2,s.short]
  have hh := Plane.rows u.good
  exact (((hh.zoom hr).mono ((div_le_iff₀ hr).mpr (by linarith only [hx.2,s.short] :
    1 ≤ 2*(1-x))))).sub (hh.mono (by norm_num))

lemma shifted_integral (u : Wave n) (s : Large B n) (hx : x ∈ Icc 0 (width B n))
    (v : ℝ) : (∫ t in Icc 0 v,mass (shifted x u t)) ≤
      1032*(dim n*width B n) := by
  by_cases hz : x = 0
  · subst x
    simp [shifted,rescaled,mass,mul_nonneg (dim_pos n).le s.pos.le]
  let S := Finset.univ.erase (Fin.last (n+2))
  have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hz)
  have hr : 1/2 ≤ 1-x := by linarith only [hx.2,s.short]
  have hl : 1-x < 1 := by linarith
  have hc : S.card = n+2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin];omega
  let d := u.raw ∘ move S (1-x)-u.raw
  have he : ∀ t,row d t = shifted x u t := by
    intro t
    ext Y
    simp only [row,slice,d,Function.comp_apply,S,Pi.sub_apply,leave_last,shifted,rescaled]
  have hd : Fit (1/(1-x)^S.card) d := by
    have h₀ := show 0 < 1-x by linarith
    exact fit_sub (move_fit S h₀ hl.le u.good) (u.good.widen
      ((one_le_div (pow_pos h₀ _)).mpr (pow_le_one₀ h₀.le hl.le)))
  have hb : mass d ≤ 1032*(dim n*width B n) := by
    have h := Signed.scaled_L2 u.above S hr hl
    change (1-x)^S.card*mass d ≤ 516*S.card*(1-(1-x)) at h
    rw [hc,sub_sub_cancel] at h
    have h₁ := mul_le_mul_of_nonneg_right
      (power_range s hx (by omega : n+2≤n+3)).1 (mass_pos d)
    have h₂ := mul_le_mul (show (↑(n+2:ℕ):ℝ) ≤ dim n from Nat.cast_le.mpr (by omega))
      hx.2 hx.1 (dim_pos n).le
    linarith only [h,h₁,h₂]
  rw [mass,slice_integral (Fin.last (n+2)) hd.square] at hb
  have hi := (slice_integrable (Fin.last (n+2)) hd.square).integral_prod_left
  simp_rw [←he]
  exact (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun t => mass_pos (row d t)) hi).trans hb

end
end XorOpenProblems.Ky
