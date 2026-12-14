module

public import MaynardTaoAnalytic.CheckedMoments

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer Rayleigh witnesses using eleven iterates. -/
def bottom (k i : ℕ) : ℤ :=
  let coeff : List ℤ := match k with
    | 3 => [-58458914, 4218645362, -91654617467, 914269970347, -5026565052649, 16722378379257, -35360348093318, 48519113318044, -43002507830990, 23732836970786, -7411674172613, 1000000000000]
    | 4 => [-323190822, 21421054192, -406716055385, 3476127088522, -16234794736857, 45725387483177, -81771197024412, 94872480891634, -71103355146907, 33185353501746, -8764410569045, 1000000000000]
    | 5 => [-1249513984, 70919666892, -1164816953498, 8763312897506, -36265525961931, 90775913224716, -144522070696816, 149450369559512, -99911758565104, 41618165218882, -9813739526494, 1000000000000]
    | 6 => [-2966387205, 154351434990, -2367214377028, 16563883778334, -63536609955944, 147110915306621, -216384230633817, 206573951244105, -127426294541631, 48958400413909, -10645261536865, 1000000000000]
    | 7 => [-5871573109, 292903852928, -4243465165832, 27852758811459, -100112195676402, 217193407204500, -299360093863066, 267812404306668, -154815242465438, 55742997850066, -11358865147514, 1000000000000]
    | 8 => [-10837917718, 508928282691, -6924716544390, 42856859515418, -145687594444733, 299344277452594, -390976759794735, 331528118115960, -181670911277147, 62012216543323, -11980236375471, 1000000000000]
    | 9 => [-17656186602, 787136918112, -10225928440963, 60659378713664, -197765425213731, 389505594370770, -487309723988327, 395593150239615, -207458951447506, 67756323218294, -12523150301837, 1000000000000]
    | 10 => [-26329699725, 1134879559572, -14286391056690, 82029865748947, -258278539575758, 490395738858824, -590826171929572, 461607986115671, -232923917086511, 73190702952420, -13015248217486, 1000000000000]
    | 11 => [-38040622258, 1596585273025, -19524624579357, 108554542465760, -330229688703747, 605202403445665, -703608364155290, 530533130486318, -258428396635451, 78416651266333, -13469987152186, 1000000000000]
    | 12 => [-54078341871, 2205845089830, -26134403302197, 140486373305337, -412984350207601, 731666360431538, -822875476280444, 600649326171606, -283427788842557, 83358783273778, -13885314300677, 1000000000000]
    | _ => []
  coeff[i]?.getD 0

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem lower3 : 164644048/100000000 < Mk_val 3 := by
  have h := lower_exact (n:=2) (by decide) (by decide) (bottom 3) 164644048 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower4 : 184540787/100000000 < Mk_val 4 := by
  have h := lower_exact (n:=3) (by decide) (by decide) (bottom 4) 184540787 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower5 : 200714469/100000000 < Mk_val 5 := by
  have h := lower_exact (n:=4) (by decide) (by decide) (bottom 5) 200714469 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower6 : 214374003/100000000 < Mk_val 6 := by
  have h := lower_exact (n:=5) (by decide) (by decide) (bottom 6) 214374003 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower7 : 226214079/100000000 < Mk_val 7 := by
  have h := lower_exact (n:=6) (by decide) (by decide) (bottom 7) 226214079 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower8 : 236672567/100000000 < Mk_val 8 := by
  have h := lower_exact (n:=7) (by decide) (by decide) (bottom 8) 236672567 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower9 : 246043886/100000000 < Mk_val 9 := by
  have h := lower_exact (n:=8) (by decide) (by decide) (bottom 9) 246043886 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower10 : 254535721/100000000 < Mk_val 10 := by
  have h := lower_exact (n:=9) (by decide) (by decide) (bottom 10) 254535721 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower11 : 262300033/100000000 < Mk_val 11 := by
  have h := lower_exact (n:=10) (by decide) (by decide) (bottom 11) 262300033 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lower12 : 269451181/100000000 < Mk_val 12 := by
  have h := lower_exact (n:=11) (by decide) (by decide) (bottom 12) 269451181 100000000
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

end
end MaynardTaoAnalytic.Certificate

