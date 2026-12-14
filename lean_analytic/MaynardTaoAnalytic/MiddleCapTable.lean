module

public import MaynardTaoAnalytic.ResidualEndpoints

@[expose] public section

/-! Kernel proof of the complementary block estimate in Certificate C.
Group adjacent residual indices with the same integer m. For each group,
monotonicity allows the upper endpoint's unweighted bound to serve every
index in the group. All exponential tests use integer arithmetic. -/
namespace MaynardTaoAnalytic
open Real

abbrev ResidualCapRow := ℕ × ℕ × ℕ × ℕ

/-- (last s, m, upper bound for M_s in billionths, upper log(m/6) in billionths). -/
def residualCapRows : List ResidualCapRow :=
  [(4, 9, 1848392482, 405465109),
   (5, 11, 2011797391, 606135804),
   (6, 12, 2150111364, 693147181),
   (7, 14, 2270228508, 847297861),
   (8, 15, 2376504620, 916290732),
   (9, 16, 2471877650, 980829254),
   (11, 17, 2637684801, 1041453875),
   (12, 18, 2710807255, 1098612289),
   (13, 19, 2778695138, 1152679510),
   (15, 20, 2901482359, 1203972805),
   (16, 21, 2957427971, 1252762969),
   (18, 22, 3060393627, 1299282985),
   (20, 23, 3153402394, 1343734747),
   (22, 24, 3238234952, 1386294362),
   (24, 25, 3316230084, 1427116356),
   (26, 26, 3388420400, 1466337069),
   (29, 27, 3487556396, 1504077397),
   (31, 28, 3548453445, 1540445041),
   (34, 29, 3633219935, 1575536361),
   (37, 30, 3711221188, 1609437913),
   (40, 31, 3783466107, 1642227736),
   (44, 32, 3872194045, 1673976434),
   (48, 33, 3953566990, 1704748093),
   (52, 34, 4028719086, 1734601056),
   (56, 35, 4098539904, 1763588593),
   (61, 36, 4179388429, 1791759470),
   (66, 37, 4254110969, 1819158444),
   (71, 38, 4323575304, 1845826691),
   (77, 39, 4400960757, 1871802177),
   (83, 40, 4472728908, 1897119985),
   (90, 41, 4550369330, 1921812598),
   (97, 42, 4622364218, 1945910150),
   (104, 43, 4689482073, 1969440647),
   (112, 44, 4761007871, 1992430165),
   (121, 45, 4835755467, 2014903021),
   (130, 46, 4905267276, 2036881928),
   (140, 47, 4977193807, 2058388133),
   (150, 48, 5044263719, 2079441542),
   (161, 49, 5113163143, 2100060829),
   (173, 50, 5183252593, 2120263537),
   (186, 51, 5253993954, 2140066164),
   (200, 52, 5324942077, 2159484250),
   (214, 53, 5391168391, 2178532445),
   (229, 54, 5457554118, 2197224578),
   (246, 55, 5527802277, 2215573717),
   (263, 56, 5593421796, 2233592222),
   (282, 57, 5661985033, 2251291799),
   (302, 58, 5729398536, 2268683542),
   (323, 59, 5795595343, 2285777975),
   (345, 60, 5860531465, 2302585093),
   (369, 61, 5926858592, 2319114395),
   (395, 62, 5994060602, 2335374916),
   (422, 63, 6059363997, 2351375258),
   (451, 64, 6125048379, 2367123615),
   (481, 65, 6188733661, 2382627801),
   (514, 66, 6254391342, 2397895273),
   (549, 67, 6319609571, 2412933151),
   (586, 68, 6384214354, 2427748236),
   (625, 69, 6448068560, 2442347036),
   (667, 70, 6512553995, 2456735773),
   (711, 71, 6575921265, 2470920408),
   (758, 72, 6639442545, 2484906650),
   (808, 73, 6702857675, 2498699972),
   (861, 74, 6765952754, 2512305624),
   (918, 75, 6829637083, 2525728645),
   (977, 76, 6891540430, 2538973872),
   (1041, 77, 6954617778, 2552045953),
   (1109, 78, 7017541798, 2564949358),
   (1180, 79, 7079269099, 2577688384),
   (1256, 80, 7141373154, 2590267166),
   (1337, 81, 7203571440, 2602689686),
   (1423, 82, 7265628451, 2614959779),
   (1514, 83, 7327350164, 2627081139),
   (1610, 84, 7388578638, 2639057330),
   (1712, 85, 7449769058, 2650891788),
   (1821, 86, 7511265883, 2662587828),
   (1936, 87, 7572290575, 2674148650),
   (2058, 88, 7633198954, 2685577346),
   (2187, 89, 7693803993, 2696876901),
   (2324, 90, 7754381772, 2708050202),
   (2469, 91, 7814733631, 2719100038),
   (2623, 92, 7875076297, 2730029108),
   (2786, 93, 7935210400, 2740840024),
   (2959, 94, 7995308684, 2751535314),
   (3142, 95, 8055178530, 2762117423),
   (3336, 96, 8114960306, 2772588723),
   (3542, 97, 8174754768, 2782951510),
   (3759, 98, 8234098747, 2793208010),
   (3989, 99, 8293374914, 2803360381),
   (4233, 100, 8352639461, 2813410717),
   (4492, 101, 8411925962, 2823361048),
   (4765, 102, 8470830535, 2833213345),
   (5054, 103, 8529622986, 2842969520),
   (5361, 104, 8588507839, 2852631430),
   (5685, 105, 8647107446, 2862200881),
   (6028, 106, 8705614756, 2871679625),
   (6391, 107, 8764017336, 2881069366),
   (6775, 108, 8822296830, 2890371758),
   (7182, 109, 8880569679, 2899588414),
   (7611, 110, 8938524271, 2908720897),
   (8066, 111, 8996528340, 2917770733),
   (8547, 112, 9054394989, 2926739403),
   (9055, 113, 9112078674, 2935628350),
   (9593, 114, 9169744824, 2944438980),
   (9999, 115, 9211161576, 2953172660)]

private def passes (row : ResidualCapRow) : Bool :=
  let (s,m,u,v) := row
  decide (4 ≤ s ∧ 8 ≤ m ∧ m < 160 ∧
    s*(87178291200*(8000000000*s)^14)^8 < (expNumerator (u*(s-1)) (8000000000*s))^8 ∧
    m*(87178291200*8000000000^14)^8 < 6*(expNumerator v 8000000000)^8 ∧
    4*u*v*1000000*m ≤ (m-6)*(1000000*m-4)*1000000000^2)

private def covers : List ResidualCapRow → Bool
  | [] => false
  | a :: l => passes a && (decide (9999 ≤ a.1) || covers l)

def residualCapRowAt (s : ℕ) : List ResidualCapRow → ResidualCapRow
  | [] => (0,0,0,0)
  | a :: l => if s ≤ a.1 then a else residualCapRowAt s l

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem covers_all : covers residualCapRows = true := by decide +kernel

private lemma residualCapRowAt_spec {s : ℕ} (hs : s ≤ 9999) (l : List ResidualCapRow) (hl : covers l = true) :
    s ≤ (residualCapRowAt s l).1 ∧ passes (residualCapRowAt s l) = true := by
  induction l with
  | nil => simp [covers] at hl
  | cons a l ih =>
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    rw [residualCapRowAt]
    split_ifs with h
    · exact ⟨h, hl.1⟩
    · exact ih (hl.2.resolve_left (by omega))

private lemma log_le_of_power {a b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : d*(87178291200*b^14)^8 < c*(expNumerator a b)^8) :
    log ((d:ℝ)/c) ≤ 8*((a:ℝ)/b) := by
  rw [log_le_iff_le_exp (by positivity), show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (expNumerator_le a b hb) 8)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (c:ℝ)]
  exact_mod_cast h.le

private lemma row_sound {s s' m u v : ℕ} (hle : s ≤ s')
    (h : passes (s', m, u, v) = true) :
    8 ≤ m ∧ m < 160 ∧ M_var ![1-4/(m:ℝ), (4/m)*Mk_val s] ≤ 1 - (1/10^6)*(4/m) := by
  simp only [passes, decide_eq_true_eq] at h
  obtain ⟨hs, hm, hm', hx, hy, hz⟩ := h
  have hs0 : 0 < s' := by omega
  have hm0 : 0 < m := by omega
  have hm8 : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : (1:ℝ) < s' := by exact_mod_cast (by omega : 1 < s')
  have hM : Mk_val s ≤ (u:ℝ)/1000000000 := by
    have h₁ := log_le_of_power (by positivity) (by norm_num : 0 < 1) hs0
      (by simpa only [one_mul] using hx : s'*(87178291200*(8000000000*s')^14)^8 <
        1*(expNumerator (u*(s'-1)) (8000000000*s'))^8)
    push_cast [Nat.cast_sub (show 1 ≤ s' by omega)] at h₁
    rw [div_one, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h₁
    refine (Mk_val_mono hle).trans ((endpoint_Mk hs).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog := log_le_of_power (by norm_num) (by norm_num) hm0 hy
  push_cast at hlog
  refine ⟨hm, hm', residual_endpoint_of_log hm8 s hM ?_⟩
  have h₂ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*((u:ℝ)/1000000000) by positivity)
  refine h₂.trans ?_
  have hz' : (4:ℝ)*u*v*1000000*m ≤ ((m:ℝ)-6)*(1000000*m-4)*1000000000^2 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr hz
    push_cast [Nat.cast_sub (by omega : 6 ≤ m), Nat.cast_sub (by omega : 4 ≤ 1000000*m)] at h'
    norm_num
    exact h'
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  rw [mul_assoc ((m:ℝ)-6), show (1-1/10^6*(4/(m:ℝ)))*m = m-4/10^6 by field_simp]
  linarith

/-- The integer m used to define the residual cap 1-4/m. -/
def residualMultiplier (s : ℕ) := (residualCapRowAt s residualCapRows).2.1

/-- Every one of the 9,996 residual indices has a verified complementary block
with the required stability margin. No Python result is imported. -/
theorem cap_endpoints_four_to_9999 {s : ℕ} (_hs : 4 ≤ s) (hs' : s ≤ 9999) :
    let m := residualMultiplier s
    8 ≤ m ∧ m < 160 ∧ M_var ![1-4/(m:ℝ), (4/m)*Mk_val s] ≤ 1 - (1/10^6)*(4/m) := by
  have h := residualCapRowAt_spec hs' residualCapRows covers_all
  unfold residualMultiplier
  generalize residualCapRowAt s residualCapRows = a at h ⊢
  obtain ⟨t,m,u,v⟩ := a
  exact row_sound (s' := t) (m := m) (u := u) (v := v) h.1 h.2

end MaynardTaoAnalytic
