module

public import MaynardTaoAnalytic.SharpBand

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Empirical distribution on a finite grid with a cardinality bound. -/
open Set
variable {n : ℕ} {q b α N : ℝ}

def cdf (u : Vec n) (q : ℝ) :=
  ((Finset.univ.filter fun i => u i ≤ q).card:ℝ) / (n:ℝ)

def near (u : Vec n) (a : ℝ) := ∀ q ∈ Icc (0:ℝ) 1,|cdf u q-q| ≤ a

def quant (b : ℝ) (x : Vec n) : Vec n := fun i => quantile b (x i)

lemma cdf_mono (u : Vec n) : Monotone (cdf u) := by
  intro q r h
  unfold cdf
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  exact fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩

lemma cdf_sum (u : Vec n) (q : ℝ) :
    (∑ i,event (Iic q) (u i)) = ((Finset.univ.filter fun i => u i ≤ q).card:ℝ) := by
  unfold event
  simp only [indicator,mem_Iic]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

lemma event_mean (hq : q ∈ Icc (0:ℝ) 1) : mean (event (Iic q)) = q := by
  have he : Icc (0:ℝ) 1 ∩ Iic q = Icc 0 q := by ext t;simp;grind
  rw [mean,event,setIntegral_indicator measurableSet_Iic,he,setIntegral_const,
    smul_eq_mul,mul_one,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hq.1]

lemma event_avg (q b : ℝ) (x : Vec n) : avg b (event (Iic q)) x = cdf (quant b x) q := by
  rw [avg,cdf,← cdf_sum];rfl

lemma event_mean' (hq : q ∈ Icc (0:ℝ) 1) : mean (event (Ioi q)) = 1-q := by
  have he : Icc (0:ℝ) 1 ∩ Ioi q = Ioc q 1 := by ext t;simp;grind
  rw [mean,event,setIntegral_indicator measurableSet_Ioi,he,setIntegral_const,
    smul_eq_mul,mul_one,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]

lemma event_avg' (q b : ℝ) (x : Vec (n+1)) :
    avg b (event (Ioi q)) x = 1-cdf (quant b x) q := by
  have he (i) : sample b i (event (Ioi q)) x = 1 - event (Iic q) (quant b x i) := by
    unfold sample event quant
    by_cases h : quantile b (x i) ≤ q
    · simp [h,not_lt.mpr h]
    simp [h,lt_of_not_ge h]
  rw [avg,Finset.sum_congr rfl (fun i _ => he i),Finset.sum_sub_distrib,cdf_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin,sub_div,
    div_self (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0),cdf]

structure Grid (α : ℝ) (S : Finset ℝ) : Prop where
  bound : (S.card:ℝ) ≤ 3/α
  valid : ∀ q ∈ S,q ∈ Icc (0:ℝ) 1
  cover : ∀ q ∈ Icc (0:ℝ) 1,∃ a ∈ S,∃ b ∈ S,a ≤ q ∧ q ≤ b ∧ b-a < α

lemma fine_grid (ha : 0 < α) (hb : α ≤ 1) : ∃ S,Grid α S := by
  let m := ⌊1/α⌋₊+1
  have hm : 1/α < m := by unfold m;rw [Nat.cast_succ];exact Nat.lt_floor_add_one _
  have hm0 := (one_div_pos.mpr ha).trans hm
  let S := (Finset.range (m+1)).image (fun i : ℕ => (i:ℝ)/m)
  have hS (i : ℕ) (hi : i ≤ m) : (i:ℝ)/m ∈ S :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  refine ⟨S,?_,?_,?_⟩
  · have h : S.card ≤ m+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have hx : 1 ≤ 1/α := (one_le_div ha).mpr hb
    refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
    unfold m;push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 1/α),show 3/α = 3*(1/α) by ring]
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨by positivity,(div_le_one hm0).mpr (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
  intro q hq
  rcases hq.2.eq_or_lt with he|he
  · have h₁ : (1:ℝ) ∈ S := by simpa [div_self hm0.ne'] using hS m le_rfl
    exact ⟨1,h₁,1,h₁,he.ge,he.le,by linarith⟩
  let i := ⌊q*m⌋₊
  have h₀ : 0 ≤ q*m := mul_nonneg hq.1 hm0.le
  have hi : i < m := (Nat.floor_lt h₀).mpr (mul_lt_of_lt_one_left hm0 he)
  refine ⟨_,hS i hi.le,_,hS (i+1) hi,(div_le_iff₀ hm0).mpr (Nat.floor_le h₀),?_,?_⟩
  · rw [le_div_iff₀ hm0,Nat.cast_succ i]
    exact (Nat.lt_floor_add_one (q*m)).le
  · rw [← sub_div,Nat.cast_succ,add_sub_cancel_left,div_lt_iff₀ hm0]
    linarith [(div_lt_iff₀ ha).mp hm]

lemma Grid.near_of_checks {S : Finset ℝ} (hs : Grid α S) (x : Vec (n+1)) (b : ℝ)
    (ha : 0 < α) (h : ∀ q ∈ S,
      exceptional b α (event (Iic q)) x < 1 ∧ exceptional b α (event (Ioi q)) x < 1) :
    near (quant b x) (10*α) := by
  intro q hq
  obtain ⟨l,hl,r,hr,h₁,h₂,h₃⟩ := hs.cover q hq
  have hv := exceptional_lt ha (h l hl).2
  have hw := exceptional_lt ha (h r hr).1
  rw [event_avg',event_mean' (hs.valid l hl)] at hv
  rw [event_avg,event_mean (hs.valid r hr)] at hw
  rw [abs_le]
  exact ⟨by linarith [cdf_mono (quant b x) h₁],by linarith [cdf_mono (quant b x) h₂]⟩

end
end MaynardTaoAnalytic.Gap

