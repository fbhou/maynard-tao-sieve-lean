module

public import MaynardTaoAnalytic.SymmetricTriple

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Extract the symmetric ground state with its pointwise equation. -/
open Relative Low Gap Set

def point (x y z : ℝ) : Vec 3 := ![x,y,z]
def triple (F : Vec 3 → ℝ) (x y z : ℝ) := F (point x y z)
def gather (f : Ternary) (p : Vec 3) := f (p 0) (p 1) (p 2)

lemma point_full (p : Vec 3) : point (p 0) (p 1) (p 2) = p := by
  ext i;fin_cases i <;> rfl

lemma point_mem (x y z : ℝ) : point x y z ∈ simplex 3 ↔ solid x y z := by
  simp [simplex,point,Fin.forall_fin_succ,Fin.sum_univ_succ,solid,add_assoc,and_assoc]

lemma solid_of_mem {p : Vec 3} (hp : p ∈ simplex 3) :
    solid (p 0) (p 1) (p 2) := (point_mem _ _ _).mp (by rw [point_full];exact hp)

variable {F : Vec 3 → ℝ}

lemma triple_sym (hf : Symmetric F) : S3 (triple F) := by
  have hf' (x y z : ℝ) : triple F x y z = triple F y x z := by
    have he : point y x z = point x y z ∘ Equiv.swap 0 1 := by
      ext i;fin_cases i <;> simp [point,Equiv.swap_apply_def]
    rw [triple,triple,he,hf.sym]
  refine ⟨?_,hf',?_⟩
  · intro α _ x y z hx hy hz
    refine hf.toFit.toBFn.comp (u:=fun a => point (x a) (y a) (z a)) ?_
    rw [measurable_pi_iff]
    intro i;fin_cases i
    · exact hx.meas
    · exact hy.meas
    exact hz.meas
  intro x y z
  have he : point y z x = point y x z ∘ Equiv.swap 1 2 := by
    ext i;fin_cases i <;> simp [point,Equiv.swap_apply_def]
  rw [hf' x y z,triple,triple,he,hf.sym]

lemma last_univ (hf : Fit 1 F) (x y : ℝ) :
    (∫ z,triple F x y z) = lastRow (triple F) x y := by
  apply zero_extend_int measurableSet_Icc
  intro z hz
  by_contra hn
  exact hz ((point_mem _ _ _).mp (hf.supp _ hn)).right

lemma lines_three (hf : Symmetric F) (x y z : ℝ) :
    (∑ i,line i F (point x y z)) = opThree (triple F) x y z := by
  have h0 (t : ℝ) : Function.update (point x y z) 0 t = point t y z := by
    ext i;fin_cases i <;> simp [point,Function.update]
  have h1 (t : ℝ) : Function.update (point x y z) 1 t = point x t z := by
    ext i;fin_cases i <;> simp [point,Function.update]
  have h2 (t : ℝ) : Function.update (point x y z) 2 t = point x y t := by
    ext i;fin_cases i <;> simp [point,Function.update]
  have h := triple_sym hf
  rw [Fin.sum_univ_three,opThree,← last_univ hf.toFit,← last_univ hf.toFit,← last_univ hf.toFit]
  unfold line
  simp_rw [h0,h1,h2,← show ∀ a b c,triple F a b c = F (point a b c) from fun _ _ _ => rfl,
    show ∀ t,triple F t y z = triple F y z t from fun _ => h.cycle _ _ _,
    show ∀ t,triple F x t z = triple F x z t from fun _ => h.tail _ _ _]
  ring

structure Ground (f : Ternary) : Prop extends S3 f where
  pos : ∀ x y z,solid x y z → 0 < f x y z
  eqn : ∀ x y z,solid x y z → opThree f x y z = Mk_val 3*f x y z
  cont : ContinuousOn (gather f) (simplex 3)

lemma ground_exists : ∃ f,Ground f := by
  obtain ⟨g,hg,he,_,hne,hE⟩ := maximizer_continuous_pos_lipschitz 2 (units 3) (units_pos _)
  have h₀ : 0 ≤ᵐ[μSimplex 3] (toL2 g : Vec 3 → ℝ) := by
    filter_upwards [toL2_ae_eq g,ae_restrict_mem (simplex_measurableSet _)] with p h hp
    rw [h,extSimplex_of_mem g hp];exact (hg _).le
  have hF := sym_C (g:=g) (fun σ =>
    maximizer_perm_invariant (units_pos _) (σ:=σ) rfl hne h₀ hE)
  refine ⟨_,triple_sym hF,?_,?_,?_⟩
  · intro x y z hx
    rw [triple,extSimplex_of_mem _ ((point_mem _ _ _).mpr hx)];exact hg _
  · intro x y z hxyz
    have hs := (point_mem _ _ _).mpr hxyz
    have h := congrArg (fun q : CSimplex 3 => q ⟨point x y z,hs⟩) he
    simp only [A_u_C,units,sum_apply,one_smul,A_C_op_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,
      ← hF.toFit.trial.raw] at h
    rw [← lines_three hF,triple,extSimplex_of_mem _ hs]
    exact h
  rw [continuousOn_iff_continuous_domRestrict]
  suffices heq : (simplex 3).domRestrict (gather (triple (extSimplex g))) = ⇑g by rw [heq];exact g.continuous
  funext p
  change extSimplex g (point (p.val 0) (p.val 1) (p.val 2)) = g p
  rw [point_full,extSimplex_of_mem _ p.property]

end
end MaynardTaoAnalytic.Quartic

