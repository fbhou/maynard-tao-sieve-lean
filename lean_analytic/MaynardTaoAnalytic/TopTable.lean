module

public import MaynardTaoAnalytic.ExactTemple
public import MaynardTaoAnalytic.PlaneTensor

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer upper bounds for the principal norms. -/
def topVector (k i : ℕ) : ℤ :=
  let coeff : List ℤ := match k with
    | 3 => [14086089733, -886736006222, 16326237000428, -137025888700209, 626653496990975, -1702499107242105, 2861045623716070, -2997071399666596, 1902629262832104, -669187249200782, 100000000000000]
    | 4 => [70649377330, -3929771596925, 63339183927500, -454958218355699, 1760899799500960, -4030386569767720, 5698078872314248, -5021257747034525, 2682578636653795, -794411583222553, 100000000000000]
    | 5 => [245248413828, -11988296774373, 166944911775846, -1050350481985666, 3583406924953305, -7254018359635052, 9092021255834009, -7115952415428882, 3381195994357769, -891511853949703, 100000000000000]
    | 6 => [571939352427, -25093291414671, 321625813467770, -1869388268846464, 5882725121745630, -10969289249383614, 12656665131905041, -9118024082647767, 3988279829115999, -968175219909559, 100000000000000]
    | 7 => [1067686177746, -44706109669497, 543315604495444, -2966585915941649, 8738852034855999, -15240149124871150, 16449252794792273, -11090859457658947, 4542730380896356, -1033106916705267, 100000000000000]
    | 8 => [1876194437797, -74524006459292, 851749142708373, -4368776361733069, 12118164630305750, -19947937618787624, 20361231150669382, -13000698458014328, 5047464109074342, -1088761397469311, 100000000000000]
    | 9 => [2987993623787, -112086543426610, 1211569420060581, -5906597017491903, 15636205647589309, -24624426723803123, 24078751236070518, -14738891267782667, 5487564250573947, -1135248973382095, 100000000000000]
    | 10 => [4245165253868, -152308974176682, 1583003132680555, -7453827614947403, 19095822738486526, -29115622117055232, 27558405208073614, -16321112754883490, 5876368097840152, -1175038719545032, 100000000000000]
    | 11 => [5599385386608, -195165519380128, 1977528210003261, -9087563761625574, 22702411387965084, -33709714251602614, 31034911720808018, -17860048016610009, 6243675361506757, -1211489847256606, 100000000000000]
    | 12 => [7181887714319, -245375986286574, 2437303410429404, -10960833507805985, 26738999796383059, -38706380636991032, 34700668566370723, -19431366235449452, 6606632492828141, -1246341719363742, 100000000000000]
    | _ => []
  coeff[i]?.getD 0

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem upper3 : Gap.second 1 ≤ 15000/10000 := by
  rw [Low.second_three]
  have h := Low.plane_range.2
  unfold Low.plane at h
  linarith

theorem top3 : Mk_val 3 < 16464405/10000000 := by
  have h := upper_exact (n:=1) (by decide) (by decide) (topVector 3) 15000 10000 16464405 10000000
    (by decide) (by decide) (by push_cast;exact upper3) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top4 : Mk_val 4 < 18454084/10000000 := by
  have h := upper_exact (n:=2) (by decide) (by decide) (topVector 4) 16900 10000 18454084 10000000
    (by decide) (by decide) (by push_cast;exact upper4.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top5 : Mk_val 5 < 20071509/10000000 := by
  have h := upper_exact (n:=3) (by decide) (by decide) (topVector 5) 18900 10000 20071509 10000000
    (by decide) (by decide) (by push_cast;exact upper5.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top6 : Mk_val 6 < 21437805/10000000 := by
  have h := upper_exact (n:=4) (by decide) (by decide) (topVector 6) 20550 10000 21437805 10000000
    (by decide) (by decide) (by push_cast;exact upper6.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top7 : Mk_val 7 < 22623322/10000000 := by
  have h := upper_exact (n:=5) (by decide) (by decide) (topVector 7) 22000 10000 22623322 10000000
    (by decide) (by decide) (by push_cast;exact upper7.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top8 : Mk_val 8 < 23674470/10000000 := by
  have h := upper_exact (n:=6) (by decide) (by decide) (topVector 8) 23250 10000 23674470 10000000
    (by decide) (by decide) (by push_cast;exact upper8.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top9 : Mk_val 9 < 24629303/10000000 := by
  have h := upper_exact (n:=7) (by decide) (by decide) (topVector 9) 24350 10000 24629303 10000000
    (by decide) (by decide) (by push_cast;exact upper9.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top10 : Mk_val 10 < 25567175/10000000 := by
  have h := upper_exact (n:=8) (by decide) (by decide) (topVector 10) 25350 10000 25567175 10000000
    (by decide) (by decide) (by push_cast;exact upper10.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top11 : Mk_val 11 < 26513411/10000000 := by
  have h := upper_exact (n:=9) (by decide) (by decide) (topVector 11) 26160 10000 26513411 10000000
    (by decide) (by decide) (by push_cast;exact upper11.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem top12 : Mk_val 12 < 31537167/10000000 := by
  have h := upper_exact (n:=10) (by decide) (by decide) (topVector 12) 26935 10000 31537167 10000000
    (by decide) (by decide) (by push_cast;exact upper12.2) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end
end MaynardTaoAnalytic.Certificate

