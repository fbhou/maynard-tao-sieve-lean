import WcntSmoothGaps.Basic

/-!
# Kernel-Verified Champion Smooth Admissible Tuples for WCNT 96:12

Every smoothness, strict-sortedness, diameter, palindromicity, and all-prime admissibility
property below is checked **directly by the Lean 4 kernel** (ZERO `sorry`, ZERO custom axioms,
ZERO `native_decide`!).

Conditional prime-gap corollaries take `DHL k` explicitly as a mathematical hypothesis (NEVER an axiom).
-/

namespace WcntSmoothGaps

/-- Unconditional 47-smooth admissible 50-tuple (`M = 210`, diameter `35,280`), constructed
    in the signed 7-smooth set `S_7[-84, 84]` (`H50 = 210 * (A50 + 84)`), for Polymath 8b's
    peer-reviewed unconditional `DHL[50, 2]`. -/
def H50 : List Nat :=
  [0, 2520, 5040, 6300, 7560, 8820, 10080, 11340, 11760, 12600,
   13440, 13860, 14280, 14490, 14700, 15120, 15540, 15750, 15960, 16380,
   16800, 17010, 17220, 18060, 18270, 18480, 18900, 19320, 19530, 19740,
   20160, 20580, 20790, 21000, 21420, 21840, 22050, 22680, 23310, 23520,
   23940, 24360, 25200, 26040, 26460, 27720, 28980, 30240, 32760, 35280]

/-- 47-smooth admissible 49-tuple (`M = 210`, diameter `32,760`, literal prefix of `H50`),
    for Stadlmann's `DHL[49, 2]` (`arXiv:2608.31126v1`, Aug 31, 2026). -/
def H49 : List Nat :=
  [0, 2520, 5040, 6300, 7560, 8820, 10080, 11340, 11760, 12600,
   13440, 13860, 14280, 14490, 14700, 15120, 15540, 15750, 15960, 16380,
   16800, 17010, 17220, 18060, 18270, 18480, 18900, 19320, 19530, 19740,
   20160, 20580, 20790, 21000, 21420, 21840, 22050, 22680, 23310, 23520,
   23940, 24360, 25200, 26040, 26460, 27720, 28980, 30240, 32760]

/-- Champion 37-smooth palindromic admissible 40-tuple (`M = 30`, diameter `21,600`),
    for `DHL[40, 2]` (OpenAI `PrimeGaps186`, Aug 30, 2026 — provisional/preprint). -/
def H40 : List Nat :=
  [0, 1800, 3600, 5400, 6300, 7200, 7800, 8100, 8400, 8550,
   9000, 9450, 9600, 9720, 9900, 10080, 10200, 10350, 10440, 10500,
   11100, 11160, 11250, 11400, 11520, 11700, 11880, 12000, 12150, 12600,
   13050, 13200, 13500, 13800, 14400, 15300, 16200, 18000, 19800, 21600]

/-- Champion 37-smooth admissible 39-tuple (`M = 6`, diameter `4,320`),
    for `DHL[39, 2]` (R. T. Sharifi, UCLA, Sept 4, 2026 — provisional/preprint). -/
def H39 : List Nat :=
  [0, 360, 720, 1080, 1260, 1440, 1560, 1620, 1680, 1710,
   1800, 1890, 1920, 1944, 1980, 2016, 2040, 2070, 2088, 2100,
   2220, 2250, 2280, 2304, 2340, 2376, 2400, 2430, 2520, 2610,
   2640, 2700, 2760, 2880, 3060, 3240, 3600, 3960, 4320]

/-- Champion 37-smooth admissible 38-tuple (`M = 6`, diameter `3,960`, literal prefix of `H39`),
    for `DHL[38, 2]` (Zhao Song & Song Yue, `arXiv:2612.03693`, Dec 2, 2026 — provisional/preprint). -/
def H38 : List Nat :=
  [0, 360, 720, 1080, 1260, 1440, 1560, 1620, 1680, 1710,
   1800, 1890, 1920, 1944, 1980, 2016, 2040, 2070, 2088, 2100,
   2220, 2250, 2280, 2304, 2340, 2376, 2400, 2430, 2520, 2610,
   2640, 2700, 2760, 2880, 3060, 3240, 3600, 3960]

/-- Next-threshold 31-smooth admissible 36-tuple (`M = 30`, diameter `18,000`),
    ready for `DHL[36, 2]` (`S = {p ≤ 31}`, `|S| = 11`). -/
def H36 : List Nat :=
  [0, 1800, 3600, 4500, 5400, 6000, 6300, 6600, 6750, 7200,
   7500, 7560, 7650, 7800, 7920, 8100, 8280, 8400, 8550, 8640,
   8700, 9300, 9360, 9450, 9600, 9900, 10200, 10350, 10800, 11400,
   11700, 12600, 13500, 14400, 16200, 18000]

/-- Exact EH benchmark: narrowest 5-smooth admissible 5-tuple (`S = {2, 3, 5}`, diameter `12`). -/
def H5 : List Nat := [0, 2, 6, 8, 12]

/-- Exact GEH benchmark: narrowest 3-smooth admissible 3-tuple (`S = {2, 3}`, diameter `6`). -/
def H3 : List Nat := [0, 2, 6]

/-! ### Kernel-Verified Specifications (Pure `decide`, Zero `native_decide`, Zero Axioms) -/

theorem H50_length : H50.length = 50 := rfl
theorem H50_diameter : Diameter H50 = 35280 := rfl
theorem H50_sorted : StrictlySorted H50 := strictlySorted_of_bool (by decide)
theorem H50_admissible : IsAdmissible H50 := isAdmissible_of_bool (by decide)
theorem H50_smooth47 : AllPairwiseDiffsSmooth 47 H50 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)

theorem H49_length : H49.length = 49 := rfl
theorem H49_diameter : Diameter H49 = 32760 := rfl
theorem H49_prefix_of_H50 : H50 = H49 ++ [35280] := rfl
theorem H49_sorted : StrictlySorted H49 := strictlySorted_of_bool (by decide)
theorem H49_admissible : IsAdmissible H49 := isAdmissible_of_bool (by decide)
theorem H49_smooth47 : AllPairwiseDiffsSmooth 47 H49 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)

theorem H40_length : H40.length = 40 := rfl
theorem H40_diameter : Diameter H40 = 21600 := rfl
theorem H40_palindromic : IsPalindromicZero H40 := by unfold IsPalindromicZero; decide
theorem H40_sorted : StrictlySorted H40 := strictlySorted_of_bool (by decide)
theorem H40_admissible : IsAdmissible H40 := isAdmissible_of_bool (by decide)
theorem H40_smooth37 : AllPairwiseDiffsSmooth 37 H40 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)

theorem H39_length : H39.length = 39 := rfl
theorem H39_diameter : Diameter H39 = 4320 := rfl
theorem H39_sorted : StrictlySorted H39 := strictlySorted_of_bool (by decide)
theorem H39_admissible : IsAdmissible H39 := isAdmissible_of_bool (by decide)
theorem H39_smooth37 : AllPairwiseDiffsSmooth 37 H39 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 14) (by decide)

theorem H38_length : H38.length = 38 := rfl
theorem H38_diameter : Diameter H38 = 3960 := rfl
theorem H38_prefix_of_H39 : H39 = H38 ++ [4320] := rfl
theorem H38_sorted : StrictlySorted H38 := strictlySorted_of_bool (by decide)
theorem H38_admissible : IsAdmissible H38 := isAdmissible_of_bool (by decide)
theorem H38_smooth37 : AllPairwiseDiffsSmooth 37 H38 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 14) (by decide)

theorem H36_length : H36.length = 36 := rfl
theorem H36_diameter : Diameter H36 = 18000 := rfl
theorem H36_sorted : StrictlySorted H36 := strictlySorted_of_bool (by decide)
theorem H36_admissible : IsAdmissible H36 := isAdmissible_of_bool (by decide)
theorem H36_smooth31 : AllPairwiseDiffsSmooth 31 H36 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 16) (by decide)

theorem H5_length : H5.length = 5 := rfl
theorem H5_diameter : Diameter H5 = 12 := rfl
theorem H5_sorted : StrictlySorted H5 := strictlySorted_of_bool (by decide)
theorem H5_admissible : IsAdmissible H5 := isAdmissible_of_bool (by decide)
theorem H5_smooth5 : AllPairwiseDiffsSmooth 5 H5 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 5) (by decide)

theorem H3_length : H3.length = 3 := rfl
theorem H3_diameter : Diameter H3 = 6 := rfl
theorem H3_sorted : StrictlySorted H3 := strictlySorted_of_bool (by decide)
theorem H3_admissible : IsAdmissible H3 := isAdmissible_of_bool (by decide)
theorem H3_smooth3 : AllPairwiseDiffsSmooth 3 H3 :=
  allPairwiseDiffsSmooth_of_bool (fuel := 4) (by decide)

/-! ### Main WCNT 96:12 Corollaries (Explicit `DHL k` Hypotheses) -/

theorem wcnt_96_12_unconditional_from_DHL50 (hDHL : DHL 50) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 47 (q - p) ∧ q - p ≤ 35280 :=
  dhl_implies_infinite_smooth_prime_gaps 47 H50 H50_sorted H50_admissible H50_smooth47 hDHL

theorem wcnt_96_12_from_DHL49 (hDHL : DHL 49) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 47 (q - p) ∧ q - p ≤ 32760 :=
  dhl_implies_infinite_smooth_prime_gaps 47 H49 H49_sorted H49_admissible H49_smooth47 hDHL

theorem wcnt_96_12_from_DHL40 (hDHL : DHL 40) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 37 (q - p) ∧ q - p ≤ 21600 :=
  dhl_implies_infinite_smooth_prime_gaps 37 H40 H40_sorted H40_admissible H40_smooth37 hDHL

theorem wcnt_96_12_from_DHL39 (hDHL : DHL 39) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 37 (q - p) ∧ q - p ≤ 4320 :=
  dhl_implies_infinite_smooth_prime_gaps 37 H39 H39_sorted H39_admissible H39_smooth37 hDHL

theorem wcnt_96_12_from_DHL38 (hDHL : DHL 38) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 37 (q - p) ∧ q - p ≤ 3960 :=
  dhl_implies_infinite_smooth_prime_gaps 37 H38 H38_sorted H38_admissible H38_smooth37 hDHL

theorem wcnt_96_12_next_from_DHL36 (hDHL : DHL 36) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 31 (q - p) ∧ q - p ≤ 18000 :=
  dhl_implies_infinite_smooth_prime_gaps 31 H36 H36_sorted H36_admissible H36_smooth31 hDHL

theorem wcnt_96_12_EH_from_DHL5 (hDHL : DHL 5) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 5 (q - p) ∧ q - p ≤ 12 :=
  dhl_implies_infinite_smooth_prime_gaps 5 H5 H5_sorted H5_admissible H5_smooth5 hDHL

theorem wcnt_96_12_GEH_from_DHL3 (hDHL : DHL 3) :
    ∀ N : Nat, ∃ p q : Nat,
      N ≤ p ∧ p < q ∧ IsPrime p ∧ IsPrime q ∧ IsSmooth 3 (q - p) ∧ q - p ≤ 6 :=
  dhl_implies_infinite_smooth_prime_gaps 3 H3 H3_sorted H3_admissible H3_smooth3 hDHL

end WcntSmoothGaps
