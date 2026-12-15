module
public import MeshTiles

@[expose] public section
namespace XorOpenProblems.PriceTable

def SpanOK (i n : Nat) := ∀ j,i ≤ j → j<i+n → tileCheck j = true

theorem span (i n : Nat) (h : checkN (fun j => tileCheck (i+j)) n = true) : SpanOK i n := by
  intro j hj h'
  have h₀ := checkN_all h (j-i) (by omega)
  rwa [Nat.add_sub_of_le hj] at h₀

theorem appendSpan (i m n : Nat) (h : SpanOK i m) (g : SpanOK (i+m) n) : SpanOK i (m+n) := by
  intro j hj h'
  by_cases k : j<i+m
  · exact h j hj k
  exact g j (by omega) (by omega)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem run0 : SpanOK 0 15 := span 0 15 (by decide +kernel)
private theorem run15 : SpanOK 15 15 := span 15 15 (by decide +kernel)
private theorem run30 : SpanOK 30 15 := span 30 15 (by decide +kernel)
private theorem run45 : SpanOK 45 15 := span 45 15 (by decide +kernel)
private theorem run60 : SpanOK 60 15 := span 60 15 (by decide +kernel)
private theorem run75 : SpanOK 75 15 := span 75 15 (by decide +kernel)
private theorem run90 : SpanOK 90 15 := span 90 15 (by decide +kernel)
private theorem run105 : SpanOK 105 15 := span 105 15 (by decide +kernel)
private theorem run120 : SpanOK 120 15 := span 120 15 (by decide +kernel)
private theorem run135 : SpanOK 135 15 := span 135 15 (by decide +kernel)
private theorem run150 : SpanOK 150 15 := span 150 15 (by decide +kernel)
private theorem run165 : SpanOK 165 15 := span 165 15 (by decide +kernel)
private theorem run180 : SpanOK 180 15 := span 180 15 (by decide +kernel)
private theorem run195 : SpanOK 195 15 := span 195 15 (by decide +kernel)
private theorem run210 : SpanOK 210 15 := span 210 15 (by decide +kernel)
private theorem run225 : SpanOK 225 15 := span 225 15 (by decide +kernel)
private theorem run240 : SpanOK 240 15 := span 240 15 (by decide +kernel)
private theorem run255 : SpanOK 255 15 := span 255 15 (by decide +kernel)
private theorem run270 : SpanOK 270 15 := span 270 15 (by decide +kernel)
private theorem run285 : SpanOK 285 15 := span 285 15 (by decide +kernel)
private theorem run300 : SpanOK 300 15 := span 300 15 (by decide +kernel)
private theorem run315 : SpanOK 315 15 := span 315 15 (by decide +kernel)
private theorem run330 : SpanOK 330 15 := span 330 15 (by decide +kernel)
private theorem run345 : SpanOK 345 15 := span 345 15 (by decide +kernel)
private theorem run360 : SpanOK 360 15 := span 360 15 (by decide +kernel)
private theorem run375 : SpanOK 375 15 := span 375 15 (by decide +kernel)
private theorem run390 : SpanOK 390 11 := span 390 11 (by decide +kernel)

theorem pieces_ok : SpanOK 0 401 :=
  (appendSpan 0 195 206 (appendSpan 0 90 105 (appendSpan 0 45 45 (appendSpan 0 15 30 run0 (appendSpan 15 15 15 run15 run30)) (appendSpan 45 15 30 run45 (appendSpan 60 15 15 run60 run75))) (appendSpan 90 45 60 (appendSpan 90 15 30 run90 (appendSpan 105 15 15 run105 run120)) (appendSpan 135 30 30 (appendSpan 135 15 15 run135 run150) (appendSpan 165 15 15 run165 run180)))) (appendSpan 195 105 101 (appendSpan 195 45 60 (appendSpan 195 15 30 run195 (appendSpan 210 15 15 run210 run225)) (appendSpan 240 30 30 (appendSpan 240 15 15 run240 run255) (appendSpan 270 15 15 run270 run285))) (appendSpan 300 45 56 (appendSpan 300 15 30 run300 (appendSpan 315 15 15 run315 run330)) (appendSpan 345 30 26 (appendSpan 345 15 15 run345 run360) (appendSpan 375 15 11 run375 run390)))))

end XorOpenProblems.PriceTable
