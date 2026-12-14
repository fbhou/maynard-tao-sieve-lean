module

public import MaynardTaoAnalytic.DecayFibers

@[expose] public section

namespace MaynardTaoAnalytic.Low.Decay
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The cost of the coordinate potentials is at most the norm
lost in the change of weight. -/
open Set Relative Finset
variable {n : ℕ} {σ p : ℝ} {F : Vec (n+1) → ℝ} {e ψ : ℝ → ℝ}

lemma exp_total (hs : 0 ≤ σ) {x : Vec n} (hx : x ∈ unitCube n) :
    1+∑ i,W σ (x i) ≤ exp (σ*totalX x) := by
  have hh (s : Finset (Fin n)) : 1+∑ i ∈ s,W σ (x i) ≤ exp (σ*∑ i ∈ s,x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,mul_add,exp_add,
        show W σ (x i)=exp (σ*x i)-1 from indicator_of_mem (hx i trivial) _]
      have ha := Real.one_le_exp (mul_nonneg hs (hx i trivial).1)
      have hb := Real.one_le_exp (mul_nonneg hs (sum_nonneg (s:=s) (fun j _ => (hx j trivial).1)))
      linarith only [ih,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  exact hh _

lemma total_cash (hs : 0 ≤ σ) (hf : Fit 1 F) :
    (∑ i,cube (cash σ i (tilt σ F))) ≤ square F-square (tilt σ F) := by
  have hg := (fit_tilt σ hf).toBFn
  have hi := sum_bdd univ (cash_bdd σ hg)
  have he : (∑ i,cube (cash σ i (tilt σ F))) =
      cube (fun x => ∑ i,cash σ i (tilt σ F) x) :=
    (integral_finsetSum _ (fun i _ => cube_int (cash_bdd σ hg i))).symm
  rw [he,square,square,← cube_sub hf.toBFn.sq hg.sq]
  refine cube_mono hi (hf.toBFn.sq.sub hg.sq) fun x hx => ?_
  have hx' : exp (σ*totalX x)*(tilt σ F x)^2=F x^2 := by
    rw [tilt,mul_pow,sq (exp _),← exp_add,← mul_assoc,← exp_add,
      show σ*totalX x+(-(σ*totalX x)/2+ -(σ*totalX x)/2)=0 by ring,exp_zero,one_mul]
  unfold cash
  rw [← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (exp_total hs hx) (sq_nonneg (tilt σ F x)),hx']

def costFactor (σ p : ℝ) (ψ : ℝ → ℝ) := p*plane*star σ (p-1) (normalized ψ)

lemma general_sum (hp : Profile plane ψ) (hs : 0 ≤ σ) (hs' : σ ≤ log (1+2*plane))
    (hf : Fit 1 F) (h : 0 < p) (he : BFn e)
    (hdir : ∀ f,BFn f → ip (V σ (normalized ψ)) f^2 ≤ star σ (p-1) (normalized ψ)*
      (ip e f^2+p*weighted (W σ) f))
    (hproj : ∑ i,cube (fun x => coefficient e i (tilt σ F) x ^ 2) ≤ p*square (tilt σ F)) :
    marginalQ F ≤ costFactor σ p ψ*mass F := by
  have h₁ := Finset.sum_le_sum (s:=univ) fun i _ => coordinate hp hs' hf i
  have h₂ := Finset.sum_le_sum (s:=univ) fun i _ =>
    controlled (fit_tilt σ hf).toBFn (normalized_bdd hp.toBFn) he i hdir
  rw [← Finset.mul_sum] at h₁
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at h₂
  have hi : (∑ i,cube (fun x => coefficient e i (tilt σ F) x^2))+
      p*(∑ i,cube (cash σ i (tilt σ F))) ≤ p*square F := by
    linarith only [hproj,mul_le_mul_of_nonneg_left (total_cash hs hf) h.le]
  rw [marginalQ,cube_mass hf,costFactor]
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ plane_pos.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
    (star_nn hs h (normalized ψ))) plane_pos.le).trans_eq (by ring)

end
end MaynardTaoAnalytic.Low.Decay

