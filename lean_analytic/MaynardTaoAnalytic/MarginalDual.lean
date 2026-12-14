module

public import MaynardTaoAnalytic.RowData

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Completing the square on a marginal before slicing. -/
open Set
variable {n : ℕ} {R S : ℝ} {F G H : Vec n → ℝ}

lemma dot_young (hf : Fit R F) (hg : Fit S G) (c d : ℝ) :
    2*c*d * dot F G ≤ c^2*mass F+d^2*mass G := by
  unfold dot mass
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add
    (hf.square.const_mul _) (hg.square.const_mul _)]
  exact integral_mono ((hf.prod hg.toBFn).const_mul _)
    ((hf.square.const_mul _).add (hg.square.const_mul _)) fun x => by
      nlinarith only [sq_nonneg (c*F x-d*G x)]

lemma plusInt {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x+g x) μ := hf.add hg

lemma minusInt {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x-g x) μ := hf.sub hg

lemma dot_three (hf : Fit R F) (hg : Fit R G) (hh : Fit R H) (c : ℝ) :
    0 ≤ mass F + mass G + c^2*mass H + 2*dot F G -
        2*c*dot F H - 2*c*dot G H := by
  have h₁ := plusInt hf.square hg.square
  have h₂ := plusInt h₁ (hh.square.const_mul (c^2))
  have h₃ := plusInt h₂ ((hf.prod hg.toBFn).const_mul 2)
  have h₄ := minusInt h₃ ((hf.prod hh.toBFn).const_mul (2*c))
  unfold dot mass
  simp only [← integral_const_mul]
  rw [← integral_add hf.square hg.square,← integral_add h₁ (hh.square.const_mul _),
    ← integral_add h₂ ((hf.prod hg.toBFn).const_mul _),
    ← integral_sub h₃ ((hf.prod hh.toBFn).const_mul _),
    ← integral_sub h₄ ((hg.prod hh.toBFn).const_mul _)]
  exact integral_nonneg fun x => by
    simp only [Pi.zero_apply]
    nlinarith only [sq_nonneg (F x+G x-c*H x)]

lemma Fit.mass_int {F : Vec (n+1) → ℝ} (hf : Fit R F) :
    Integrable (fun t => mass (Relative.row F t)) :=
  (slice_integrable (Fin.last n) hf.square).integral_prod_left

lemma Fit.q_int {F : Vec (n+1) → ℝ} (hf : Fit R F) (a : Fin n → ℝ) :
    Integrable (fun t => qForm a (Relative.row F t)) :=
  integrable_finsetSum _ (fun i _ => (hf.energy_int i).const_mul _)

lemma Fit.q_dual {F : Vec (n+1) → ℝ} (hf : Fit R F) (a : Fin n → ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hg : Fit S G) :
    (∫ t in Icc (0:ℝ) R,qForm a (Relative.row F t) + 2*B*dot (Relative.row F t) G)
      - B*mass G ≤ qForm (Fin.snoc a B) F := by
  have h := dot_young hf.marg hg 1 1
  rw [integral_add (hf.q_int a).integrableOn ((hf.dot_int hg).intervalInt _ _ |>.integrable.const_mul _),
    integral_const_mul,← hf.dot_marg hg,hf.q_rows,hf.energy_last]
  linarith [mul_le_mul_of_nonneg_left h hb]

lemma Fit.dual_trial {F : Vec (n+1) → ℝ} (hf : Fit 1 F) (a : Fin n → ℝ) {b L : ℝ}
    (hb : 0 < b) (hg : Fit 1 G) (hu : M_var (Fin.snoc a b) ≤ L) :
    (∫ t in Icc (0:ℝ) 1, 2*dot (Relative.row F t) G + qForm a (Relative.row F t) -
         L*mass (Relative.row F t)) ≤ mass G / b := by
  have hz := dot_young hf.marg hg b 1
  have hp : 2*dot (marginal F) G ≤ b * mass (marginal F) + mass G / b := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hb]
    linarith
  have hx := (qForm_bound hf zero_lt_one (Fin.snoc a b)).trans
    (mul_le_mul_of_nonneg_right ((one_mul _).le.trans hu) (mass_pos F))
  rw [hf.q_rows,hf.energy_last,hf.mass_rows] at hx
  have hd := ((hf.dot_int hg).intervalInt 0 1).integrable.const_mul 2
  have hq := (hf.q_int a).integrableOn (s:=Icc (0:ℝ) 1)
  rw [integral_sub (plusInt hd hq) (hf.mass_int.integrableOn.const_mul _),integral_add hd hq,
    integral_const_mul,integral_const_mul,← hf.dot_marg hg]
  linarith

end
end MaynardTaoAnalytic.Relative

