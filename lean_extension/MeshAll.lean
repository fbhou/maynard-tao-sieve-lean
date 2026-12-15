module
public import Mesh.Block00
public import Mesh.Block01
public import Mesh.Block02
public import Mesh.Block03
public import Mesh.Block04
public import Mesh.Block05
public import Mesh.Block06
public import Mesh.Block07
public import Mesh.Block08
public import Mesh.Block09
public import Mesh.Block10
public import Mesh.Block11
public import Mesh.Block12
public import Mesh.Block13
public import Mesh.Block14
public import Mesh.Block15
public import Mesh.Block16
public import Mesh.Block17
public import Mesh.Block18
public import Mesh.Block19
public import Mesh.Block20
public import Mesh.Block21
public import Mesh.Block22
public import Mesh.Block23
public import Mesh.Block24
public import Mesh.Block25
public import Mesh.Block26
public import Mesh.Block27
public import Mesh.Block28
public import Mesh.Block29
public import Mesh.Block30
public import Mesh.Block31
public import Mesh.Block32
public import Mesh.Block33
public import Mesh.Block34
public import Mesh.Block35
public import Mesh.Block36
public import Mesh.Block37
public import Mesh.Block38
public import Mesh.Block39
public import Mesh.Block40
public import Mesh.Block41
public import Mesh.Block42
public import Mesh.Block43
public import Mesh.Block44
public import Mesh.Block45
public import Mesh.Block46
public import Mesh.Block47
public import Mesh.Block48
public import Mesh.Block49
public import Mesh.Block50
public import Mesh.Block51
public import Mesh.Block52
public import Mesh.Block53
public import Mesh.Block54
public import Mesh.Block55
public import Mesh.Block56
public import Mesh.Block57
public import Mesh.Block58
public import Mesh.Block59
public import Mesh.Block60
public import Mesh.Block61
public import Mesh.Block62
public import Mesh.Block63

@[expose] public section
namespace XorOpenProblems.PriceTable

theorem checked_table : Region 0 401 :=
  (combine 0 284 117 (combine 0 200 84 (combine 0 142 58 (combine 0 100 42 (combine 0 71 29 (combine 0 50 21 Block00 Block01) (combine 71 16 13 Block02 Block03)) (combine 100 23 19 (combine 100 12 11 Block04 Block05) (combine 123 10 9 Block06 Block07))) (combine 142 32 26 (combine 142 17 15 (combine 142 8 9 Block08 Block09) (combine 159 7 8 Block10 Block11)) (combine 174 14 12 (combine 174 7 7 Block12 Block13) (combine 188 6 6 Block14 Block15)))) (combine 200 46 38 (combine 200 24 22 (combine 200 13 11 (combine 200 7 6 Block16 Block17) (combine 213 5 6 Block18 Block19)) (combine 224 11 11 (combine 224 6 5 Block20 Block21) (combine 235 5 6 Block22 Block23))) (combine 246 19 19 (combine 246 10 9 (combine 246 5 5 Block24 Block25) (combine 256 4 5 Block26 Block27)) (combine 265 10 9 (combine 265 5 5 Block28 Block29) (combine 275 4 5 Block30 Block31))))) (combine 284 63 54 (combine 284 33 30 (combine 284 17 16 (combine 284 8 9 (combine 284 4 4 Block32 Block33) (combine 292 5 4 Block34 Block35)) (combine 301 8 8 (combine 301 4 4 Block36 Block37) (combine 309 4 4 Block38 Block39))) (combine 317 15 15 (combine 317 8 7 (combine 317 4 4 Block40 Block41) (combine 325 4 3 Block42 Block43)) (combine 332 8 7 (combine 332 4 4 Block44 Block45) (combine 340 4 3 Block46 Block47)))) (combine 347 28 26 (combine 347 14 14 (combine 347 7 7 (combine 347 4 3 Block48 Block49) (combine 354 4 3 Block50 Block51)) (combine 361 7 7 (combine 361 4 3 Block52 Block53) (combine 368 4 3 Block54 Block55))) (combine 375 13 13 (combine 375 7 6 (combine 375 3 4 Block56 Block57) (combine 382 3 3 Block58 Block59)) (combine 388 7 6 (combine 388 3 4 Block60 Block61) (combine 395 3 3 Block62 Block63))))))

theorem nodal_checks (i j : Nat) (hi : i ≤ 400) (hj : j ≤ 400) :
    verify book i j = true :=
  checked_table i (Nat.zero_le i) (by omega) j (Nat.zero_le j) (by omega)

end XorOpenProblems.PriceTable
