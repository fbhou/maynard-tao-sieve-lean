import WcntSmoothGaps.ChampionTuples

/-!
# Extended Smooth Admissible Tuples and Fixed-Gap Reductions

Formalizes finite pigeonhole fixed-gap extraction (`select_gap`, `from_hits`, `transfer`)
together with the extended smooth admissible tuples `T48`, `T45`, `T37`, `T36`, and `T35`,
and the exact single-exception characterization (`only_exception`, `exception_iff`,
`avoid_exception`, `dichotomy37`) for `T37` relative to 31-smooth differences.

Every arithmetic input (`DHL k` or single-tuple `Hits H`) is passed as an explicit
hypothesis; no external number-theoretic conjecture or preprint claim is axiomatized.
-/
namespace WcntSmoothGaps.GapReview

def Repeat (d : Nat) : Prop :=
  ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ IsPrime p ∧ IsPrime (p+d)

def Fixed (B D : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ d ≤ D ∧ IsSmooth B d ∧ Repeat d

def Hits (H : List Nat) : Prop :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
    ∃ x ∈ H, ∃ y ∈ H, x < y ∧ IsPrime (n+x) ∧ IsPrime (n+y)

/-- Finite pigeonhole on the difference, without a density assumption. -/
theorem select_gap {P : Nat → Prop} {D : Nat}
    (h : ∀ N : Nat, ∃ p d : Nat, N ≤ p ∧ 0 < d ∧ d ≤ D ∧
        P d ∧ IsPrime p ∧ IsPrime (p+d)) :
    ∃ d : Nat, 0 < d ∧ d ≤ D ∧ P d ∧ Repeat d := by
  induction D with
  | zero =>
    obtain ⟨_,_,_,hp,hd,_⟩ := h 0
    omega
  | succ D ih =>
    by_cases hc : P (D+1) ∧ Repeat (D+1)
    · exact ⟨D+1, Nat.succ_pos _, Nat.le_refl _, hc⟩
    have hx : ∃ L : Nat, ∀ p : Nat, L ≤ p → P (D+1) →
        IsPrime p → IsPrime (p+(D+1)) → False := by
      apply Classical.byContradiction
      intro hn
      have obtain_at (L : Nat) :
          ∃ p : Nat, L ≤ p ∧ P (D+1) ∧ IsPrime p ∧ IsPrime (p+(D+1)) := by
        apply Classical.byContradiction
        exact fun ha => hn ⟨L,fun p hp hv h₁ h₂ => ha ⟨p,hp,hv,h₁,h₂⟩⟩
      obtain ⟨_,_,hv,_⟩ := obtain_at 0
      refine hc ⟨hv,fun N => ?_⟩
      obtain ⟨p,hp,_,h₁,h₂⟩ := obtain_at N
      exact ⟨p,hp,h₁,h₂⟩
    obtain ⟨L,hL⟩ := hx
    have h' (N : Nat) : ∃ p d : Nat, N ≤ p ∧ 0 < d ∧ d ≤ D ∧
        P d ∧ IsPrime p ∧ IsPrime (p+d) := by
      obtain ⟨p,d,hp,hd,hb,hv,h₁,h₂⟩ := h (N+L)
      have hne : d ≠ D+1 := by
        intro he
        subst d
        exact hL p (by omega) hv h₁ h₂
      exact ⟨p,d,by omega,hd,by omega,hv,h₁,h₂⟩
    obtain ⟨d,hp,hb,hv⟩ := ih h'
    exact ⟨d,hp,by omega,hv⟩

theorem from_hits {H : List Nat} {P : Nat → Prop}
    (hs : StrictlySorted H) (h : Hits H)
    (hp : ∀ x ∈ H, ∀ y ∈ H, x < y → P (y-x)) :
    ∃ d : Nat, 0 < d ∧ d ≤ Diameter H ∧ P d ∧ Repeat d := by
  apply select_gap
  intro N
  obtain ⟨n,hn,x,hx,y,hy,hxy,h₁,h₂⟩ := h N
  exact ⟨n+x,y-x,by omega,by omega,diff_le_diameter hs hx hy,hp x hx y hy hxy,h₁,
    by rw [show n+x+(y-x)=n+y by omega]; exact h₂⟩

theorem transfer {H : List Nat} {B : Nat} (hs : StrictlySorted H)
    (ha : IsAdmissible H) (hb : AllPairwiseDiffsSmooth B H) (h : DHL H.length) :
    Fixed B (Diameter H) :=
  from_hits (P:=IsSmooth B) hs (h H rfl hs ha) hb

theorem published_input (h : DHL 50) : Fixed 47 35280 :=
  transfer H50_sorted H50_admissible H50_smooth47 h

def T48 := H50.take 48

def T45 : List Nat :=
  [0, 1260, 2520, 3780, 5040, 6300, 6720, 7560, 8190,
   8820, 9240, 9450, 9660, 10080, 10500, 10710, 10920, 11340,
   11760, 11970, 12180, 13020, 13230, 13440, 13860, 14280, 14490,
   14700, 15120, 15540, 15750, 15960, 16380, 16800, 17010, 17640,
   18270, 18480, 18900, 20160, 21420, 22680, 23940, 25200, 27720]

def T37 : List Nat :=
  [0, 360, 720, 900, 1080, 1200, 1260, 1320, 1350,
   1440, 1500, 1530, 1560, 1620, 1680, 1710, 1728, 1740,
   1860, 1872, 1890, 1920, 1944, 1980, 2040, 2070, 2100,
   2160, 2250, 2280, 2340, 2400, 2520, 2700, 2880, 3240,
   3600]

def T36 := T37.filter (fun x => x != 1500)
def T35 := (T36.drop 1).map (fun x => x-360)

theorem data48 : T48.length = 48 ∧ Diameter T48 = 30240 ∧ StrictlySorted T48 ∧
    IsAdmissible T48 ∧ AllPairwiseDiffsSmooth 47 T48 :=
  ⟨rfl,rfl,strictlySorted_of_bool (by decide),isAdmissible_of_bool (by decide),
    allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)⟩

theorem use48 (h : DHL 48) : Fixed 47 30240 :=
  transfer data48.2.2.1 data48.2.2.2.1 data48.2.2.2.2 h

theorem data45 : T45.length = 45 ∧ Diameter T45 = 27720 ∧ StrictlySorted T45 ∧
    IsAdmissible T45 ∧ AllPairwiseDiffsSmooth 43 T45 :=
  ⟨rfl,rfl,strictlySorted_of_bool (by decide),isAdmissible_of_bool (by decide),
    allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)⟩

theorem use45 (h : DHL 45) : Fixed 43 27720 :=
  transfer data45.2.2.1 data45.2.2.2.1 data45.2.2.2.2 h

theorem data37 : T37.length = 37 ∧ Diameter T37 = 3600 ∧ StrictlySorted T37 ∧
    IsAdmissible T37 ∧ AllPairwiseDiffsSmooth 37 T37 :=
  ⟨rfl,rfl,strictlySorted_of_bool (by decide),isAdmissible_of_bool (by decide),
    allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)⟩

theorem use37 (h : DHL 37) : Fixed 37 3600 :=
  transfer data37.2.2.1 data37.2.2.2.1 data37.2.2.2.2 h

theorem data36 : T36.length = 36 ∧ Diameter T36 = 3600 ∧ StrictlySorted T36 ∧
    IsAdmissible T36 ∧ AllPairwiseDiffsSmooth 31 T36 :=
  ⟨rfl,rfl,strictlySorted_of_bool (by decide),isAdmissible_of_bool (by decide),
    allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)⟩

theorem use36 (h : DHL 36) : Fixed 31 3600 :=
  transfer data36.2.2.1 data36.2.2.2.1 data36.2.2.2.2 h

theorem data35 : T35.length = 35 ∧ Diameter T35 = 3240 ∧ StrictlySorted T35 ∧
    IsAdmissible T35 ∧ AllPairwiseDiffsSmooth 31 T35 :=
  ⟨rfl,rfl,strictlySorted_of_bool (by decide),isAdmissible_of_bool (by decide),
    allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)⟩

theorem use35 (h : DHL 35) : Fixed 31 3240 :=
  transfer data35.2.2.1 data35.2.2.2.1 data35.2.2.2.2 h

/-- The particular 35-tuple suffices. This does not follow from a bound
on the shortest gap or from another 35-tuple. -/
theorem single35 (h : Hits T35) : Fixed 31 3240 :=
  from_hits (P:=IsSmooth 31) data35.2.2.1 h data35.2.2.2.2

def exceptionalCheck : Bool :=
  T37.all (fun x => T37.all (fun y => if x < y then
    (x == 1500 && y == 1944) || isSmoothBool 31 16 (y-x) else true))

theorem only_exception : ∀ x ∈ T37, ∀ y ∈ T37, x < y →
    IsSmooth 31 (y-x) ∨ (x = 1500 ∧ y = 1944) := by
  have h : exceptionalCheck = true := by decide
  unfold exceptionalCheck at h
  intro x hx y hy he
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  simp only [ite_eq_left he, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
  exact hh.elim Or.inr (fun z => Or.inl (isSmooth_of_bool z))

private theorem prime37 : IsPrime 37 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have hb : d ≤ 37 := Nat.le_of_dvd (by decide) hd
  have hcheck : ∀ j : Fin 38, j.val ∣ 37 → j.val = 1 ∨ j.val = 37 := by decide
  exact hcheck ⟨d,by omega⟩ hd

theorem exception_iff (x : Nat) (hx : x ∈ T37) (y : Nat) (hy : y ∈ T37) (he : x < y) :
    ¬ IsSmooth 31 (y-x) ↔ x = 1500 ∧ y = 1944 := by
  constructor
  · exact fun hn => (only_exception x hx y hy he).resolve_left hn
  · rintro ⟨rfl,rfl⟩ hs
    exact (by decide : ¬ (37 ≤ 31)) (hs.2 37 prime37 (by decide))

/-- No universal DHL assertion is needed if the one forbidden pair
can be excluded on these particular shifts. -/
theorem avoid_exception
    (h : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
      ∃ x ∈ T37, ∃ y ∈ T37, x < y ∧ IsPrime (n+x) ∧ IsPrime (n+y) ∧
        ¬ (x = 1500 ∧ y = 1944)) :
    Fixed 31 3600 := by
  apply select_gap (P:=IsSmooth 31)
  intro N
  obtain ⟨n,hn,x,hx,y,hy,he,h₁,h₂,hnw⟩ := h N
  exact ⟨n+x,y-x,by omega,by omega,diff_le_diameter data37.2.2.1 hx hy,
    (only_exception x hx y hy he).resolve_right hnw,h₁,
    by rw [show n+x+(y-x)=n+y by omega]; exact h₂⟩

theorem dichotomy37 (h : DHL 37) : Fixed 31 3600 ∨ Repeat 444 := by
  have hit : Hits T37 := h T37 rfl data37.2.2.1 data37.2.2.2.1
  have good : ∀ x ∈ T37, ∀ y ∈ T37, x < y → IsSmooth 31 (y-x) ∨ y-x=444 := by
    intro x hx y hy he
    rcases only_exception x hx y hy he with h' | ⟨rfl,rfl⟩
    · exact Or.inl h'
    exact Or.inr rfl
  obtain ⟨d,hd,hD,hv,hr⟩ := from_hits (P:=fun d => IsSmooth 31 d ∨ d=444)
    data37.2.2.1 hit good
  rcases hv with h' | rfl
  · exact Or.inl ⟨d,hd,hD,h',hr⟩
  exact Or.inr hr

end WcntSmoothGaps.GapReview
