module
public import MeshBands

@[expose] public section
namespace XorOpenProblems.PriceTable

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem part50_0 : Checked 50 0 48 := checked 50 0 48 (by decide +kernel)
private theorem part50_48 : Checked 50 48 48 := checked 50 48 48 (by decide +kernel)
private theorem part50_96 : Checked 50 96 48 := checked 50 96 48 (by decide +kernel)
private theorem part50_144 : Checked 50 144 48 := checked 50 144 48 (by decide +kernel)
private theorem part50_192 : Checked 50 192 48 := checked 50 192 48 (by decide +kernel)
private theorem part50_240 : Checked 50 240 48 := checked 50 240 48 (by decide +kernel)
private theorem part50_288 : Checked 50 288 48 := checked 50 288 48 (by decide +kernel)
private theorem part50_336 : Checked 50 336 48 := checked 50 336 48 (by decide +kernel)
private theorem part50_384 : Checked 50 384 17 := checked 50 384 17 (by decide +kernel)

private theorem line50 : Region 50 1 :=
  singleton 50 (merge 50 0 192 209 (merge 50 0 96 96 (merge 50 0 48 48 part50_0 part50_48) (merge 50 96 48 48 part50_96 part50_144)) (merge 50 192 96 113 (merge 50 192 48 48 part50_192 part50_240) (merge 50 288 48 65 part50_288 (merge 50 336 48 17 part50_336 part50_384))))

private theorem part51_0 : Checked 51 0 48 := checked 51 0 48 (by decide +kernel)
private theorem part51_48 : Checked 51 48 48 := checked 51 48 48 (by decide +kernel)
private theorem part51_96 : Checked 51 96 48 := checked 51 96 48 (by decide +kernel)
private theorem part51_144 : Checked 51 144 48 := checked 51 144 48 (by decide +kernel)
private theorem part51_192 : Checked 51 192 48 := checked 51 192 48 (by decide +kernel)
private theorem part51_240 : Checked 51 240 48 := checked 51 240 48 (by decide +kernel)
private theorem part51_288 : Checked 51 288 48 := checked 51 288 48 (by decide +kernel)
private theorem part51_336 : Checked 51 336 48 := checked 51 336 48 (by decide +kernel)
private theorem part51_384 : Checked 51 384 17 := checked 51 384 17 (by decide +kernel)

private theorem line51 : Region 51 1 :=
  singleton 51 (merge 51 0 192 209 (merge 51 0 96 96 (merge 51 0 48 48 part51_0 part51_48) (merge 51 96 48 48 part51_96 part51_144)) (merge 51 192 96 113 (merge 51 192 48 48 part51_192 part51_240) (merge 51 288 48 65 part51_288 (merge 51 336 48 17 part51_336 part51_384))))

private theorem part52_0 : Checked 52 0 48 := checked 52 0 48 (by decide +kernel)
private theorem part52_48 : Checked 52 48 48 := checked 52 48 48 (by decide +kernel)
private theorem part52_96 : Checked 52 96 48 := checked 52 96 48 (by decide +kernel)
private theorem part52_144 : Checked 52 144 48 := checked 52 144 48 (by decide +kernel)
private theorem part52_192 : Checked 52 192 48 := checked 52 192 48 (by decide +kernel)
private theorem part52_240 : Checked 52 240 48 := checked 52 240 48 (by decide +kernel)
private theorem part52_288 : Checked 52 288 48 := checked 52 288 48 (by decide +kernel)
private theorem part52_336 : Checked 52 336 48 := checked 52 336 48 (by decide +kernel)
private theorem part52_384 : Checked 52 384 17 := checked 52 384 17 (by decide +kernel)

private theorem line52 : Region 52 1 :=
  singleton 52 (merge 52 0 192 209 (merge 52 0 96 96 (merge 52 0 48 48 part52_0 part52_48) (merge 52 96 48 48 part52_96 part52_144)) (merge 52 192 96 113 (merge 52 192 48 48 part52_192 part52_240) (merge 52 288 48 65 part52_288 (merge 52 336 48 17 part52_336 part52_384))))

private theorem part53_0 : Checked 53 0 48 := checked 53 0 48 (by decide +kernel)
private theorem part53_48 : Checked 53 48 48 := checked 53 48 48 (by decide +kernel)
private theorem part53_96 : Checked 53 96 48 := checked 53 96 48 (by decide +kernel)
private theorem part53_144 : Checked 53 144 48 := checked 53 144 48 (by decide +kernel)
private theorem part53_192 : Checked 53 192 48 := checked 53 192 48 (by decide +kernel)
private theorem part53_240 : Checked 53 240 48 := checked 53 240 48 (by decide +kernel)
private theorem part53_288 : Checked 53 288 48 := checked 53 288 48 (by decide +kernel)
private theorem part53_336 : Checked 53 336 48 := checked 53 336 48 (by decide +kernel)
private theorem part53_384 : Checked 53 384 17 := checked 53 384 17 (by decide +kernel)

private theorem line53 : Region 53 1 :=
  singleton 53 (merge 53 0 192 209 (merge 53 0 96 96 (merge 53 0 48 48 part53_0 part53_48) (merge 53 96 48 48 part53_96 part53_144)) (merge 53 192 96 113 (merge 53 192 48 48 part53_192 part53_240) (merge 53 288 48 65 part53_288 (merge 53 336 48 17 part53_336 part53_384))))

private theorem part54_0 : Checked 54 0 48 := checked 54 0 48 (by decide +kernel)
private theorem part54_48 : Checked 54 48 48 := checked 54 48 48 (by decide +kernel)
private theorem part54_96 : Checked 54 96 48 := checked 54 96 48 (by decide +kernel)
private theorem part54_144 : Checked 54 144 48 := checked 54 144 48 (by decide +kernel)
private theorem part54_192 : Checked 54 192 48 := checked 54 192 48 (by decide +kernel)
private theorem part54_240 : Checked 54 240 48 := checked 54 240 48 (by decide +kernel)
private theorem part54_288 : Checked 54 288 48 := checked 54 288 48 (by decide +kernel)
private theorem part54_336 : Checked 54 336 48 := checked 54 336 48 (by decide +kernel)
private theorem part54_384 : Checked 54 384 17 := checked 54 384 17 (by decide +kernel)

private theorem line54 : Region 54 1 :=
  singleton 54 (merge 54 0 192 209 (merge 54 0 96 96 (merge 54 0 48 48 part54_0 part54_48) (merge 54 96 48 48 part54_96 part54_144)) (merge 54 192 96 113 (merge 54 192 48 48 part54_192 part54_240) (merge 54 288 48 65 part54_288 (merge 54 336 48 17 part54_336 part54_384))))

private theorem part55_0 : Checked 55 0 48 := checked 55 0 48 (by decide +kernel)
private theorem part55_48 : Checked 55 48 48 := checked 55 48 48 (by decide +kernel)
private theorem part55_96 : Checked 55 96 48 := checked 55 96 48 (by decide +kernel)
private theorem part55_144 : Checked 55 144 48 := checked 55 144 48 (by decide +kernel)
private theorem part55_192 : Checked 55 192 48 := checked 55 192 48 (by decide +kernel)
private theorem part55_240 : Checked 55 240 48 := checked 55 240 48 (by decide +kernel)
private theorem part55_288 : Checked 55 288 48 := checked 55 288 48 (by decide +kernel)
private theorem part55_336 : Checked 55 336 48 := checked 55 336 48 (by decide +kernel)
private theorem part55_384 : Checked 55 384 17 := checked 55 384 17 (by decide +kernel)

private theorem line55 : Region 55 1 :=
  singleton 55 (merge 55 0 192 209 (merge 55 0 96 96 (merge 55 0 48 48 part55_0 part55_48) (merge 55 96 48 48 part55_96 part55_144)) (merge 55 192 96 113 (merge 55 192 48 48 part55_192 part55_240) (merge 55 288 48 65 part55_288 (merge 55 336 48 17 part55_336 part55_384))))

private theorem part56_0 : Checked 56 0 48 := checked 56 0 48 (by decide +kernel)
private theorem part56_48 : Checked 56 48 48 := checked 56 48 48 (by decide +kernel)
private theorem part56_96 : Checked 56 96 48 := checked 56 96 48 (by decide +kernel)
private theorem part56_144 : Checked 56 144 48 := checked 56 144 48 (by decide +kernel)
private theorem part56_192 : Checked 56 192 48 := checked 56 192 48 (by decide +kernel)
private theorem part56_240 : Checked 56 240 48 := checked 56 240 48 (by decide +kernel)
private theorem part56_288 : Checked 56 288 48 := checked 56 288 48 (by decide +kernel)
private theorem part56_336 : Checked 56 336 48 := checked 56 336 48 (by decide +kernel)
private theorem part56_384 : Checked 56 384 17 := checked 56 384 17 (by decide +kernel)

private theorem line56 : Region 56 1 :=
  singleton 56 (merge 56 0 192 209 (merge 56 0 96 96 (merge 56 0 48 48 part56_0 part56_48) (merge 56 96 48 48 part56_96 part56_144)) (merge 56 192 96 113 (merge 56 192 48 48 part56_192 part56_240) (merge 56 288 48 65 part56_288 (merge 56 336 48 17 part56_336 part56_384))))

private theorem part57_0 : Checked 57 0 48 := checked 57 0 48 (by decide +kernel)
private theorem part57_48 : Checked 57 48 48 := checked 57 48 48 (by decide +kernel)
private theorem part57_96 : Checked 57 96 48 := checked 57 96 48 (by decide +kernel)
private theorem part57_144 : Checked 57 144 48 := checked 57 144 48 (by decide +kernel)
private theorem part57_192 : Checked 57 192 48 := checked 57 192 48 (by decide +kernel)
private theorem part57_240 : Checked 57 240 48 := checked 57 240 48 (by decide +kernel)
private theorem part57_288 : Checked 57 288 48 := checked 57 288 48 (by decide +kernel)
private theorem part57_336 : Checked 57 336 48 := checked 57 336 48 (by decide +kernel)
private theorem part57_384 : Checked 57 384 17 := checked 57 384 17 (by decide +kernel)

private theorem line57 : Region 57 1 :=
  singleton 57 (merge 57 0 192 209 (merge 57 0 96 96 (merge 57 0 48 48 part57_0 part57_48) (merge 57 96 48 48 part57_96 part57_144)) (merge 57 192 96 113 (merge 57 192 48 48 part57_192 part57_240) (merge 57 288 48 65 part57_288 (merge 57 336 48 17 part57_336 part57_384))))

private theorem part58_0 : Checked 58 0 48 := checked 58 0 48 (by decide +kernel)
private theorem part58_48 : Checked 58 48 48 := checked 58 48 48 (by decide +kernel)
private theorem part58_96 : Checked 58 96 48 := checked 58 96 48 (by decide +kernel)
private theorem part58_144 : Checked 58 144 48 := checked 58 144 48 (by decide +kernel)
private theorem part58_192 : Checked 58 192 48 := checked 58 192 48 (by decide +kernel)
private theorem part58_240 : Checked 58 240 48 := checked 58 240 48 (by decide +kernel)
private theorem part58_288 : Checked 58 288 48 := checked 58 288 48 (by decide +kernel)
private theorem part58_336 : Checked 58 336 48 := checked 58 336 48 (by decide +kernel)
private theorem part58_384 : Checked 58 384 17 := checked 58 384 17 (by decide +kernel)

private theorem line58 : Region 58 1 :=
  singleton 58 (merge 58 0 192 209 (merge 58 0 96 96 (merge 58 0 48 48 part58_0 part58_48) (merge 58 96 48 48 part58_96 part58_144)) (merge 58 192 96 113 (merge 58 192 48 48 part58_192 part58_240) (merge 58 288 48 65 part58_288 (merge 58 336 48 17 part58_336 part58_384))))

private theorem part59_0 : Checked 59 0 48 := checked 59 0 48 (by decide +kernel)
private theorem part59_48 : Checked 59 48 48 := checked 59 48 48 (by decide +kernel)
private theorem part59_96 : Checked 59 96 48 := checked 59 96 48 (by decide +kernel)
private theorem part59_144 : Checked 59 144 48 := checked 59 144 48 (by decide +kernel)
private theorem part59_192 : Checked 59 192 48 := checked 59 192 48 (by decide +kernel)
private theorem part59_240 : Checked 59 240 48 := checked 59 240 48 (by decide +kernel)
private theorem part59_288 : Checked 59 288 48 := checked 59 288 48 (by decide +kernel)
private theorem part59_336 : Checked 59 336 48 := checked 59 336 48 (by decide +kernel)
private theorem part59_384 : Checked 59 384 17 := checked 59 384 17 (by decide +kernel)

private theorem line59 : Region 59 1 :=
  singleton 59 (merge 59 0 192 209 (merge 59 0 96 96 (merge 59 0 48 48 part59_0 part59_48) (merge 59 96 48 48 part59_96 part59_144)) (merge 59 192 96 113 (merge 59 192 48 48 part59_192 part59_240) (merge 59 288 48 65 part59_288 (merge 59 336 48 17 part59_336 part59_384))))

private theorem part60_0 : Checked 60 0 48 := checked 60 0 48 (by decide +kernel)
private theorem part60_48 : Checked 60 48 48 := checked 60 48 48 (by decide +kernel)
private theorem part60_96 : Checked 60 96 48 := checked 60 96 48 (by decide +kernel)
private theorem part60_144 : Checked 60 144 48 := checked 60 144 48 (by decide +kernel)
private theorem part60_192 : Checked 60 192 48 := checked 60 192 48 (by decide +kernel)
private theorem part60_240 : Checked 60 240 48 := checked 60 240 48 (by decide +kernel)
private theorem part60_288 : Checked 60 288 48 := checked 60 288 48 (by decide +kernel)
private theorem part60_336 : Checked 60 336 48 := checked 60 336 48 (by decide +kernel)
private theorem part60_384 : Checked 60 384 17 := checked 60 384 17 (by decide +kernel)

private theorem line60 : Region 60 1 :=
  singleton 60 (merge 60 0 192 209 (merge 60 0 96 96 (merge 60 0 48 48 part60_0 part60_48) (merge 60 96 48 48 part60_96 part60_144)) (merge 60 192 96 113 (merge 60 192 48 48 part60_192 part60_240) (merge 60 288 48 65 part60_288 (merge 60 336 48 17 part60_336 part60_384))))

private theorem part61_0 : Checked 61 0 48 := checked 61 0 48 (by decide +kernel)
private theorem part61_48 : Checked 61 48 48 := checked 61 48 48 (by decide +kernel)
private theorem part61_96 : Checked 61 96 48 := checked 61 96 48 (by decide +kernel)
private theorem part61_144 : Checked 61 144 48 := checked 61 144 48 (by decide +kernel)
private theorem part61_192 : Checked 61 192 48 := checked 61 192 48 (by decide +kernel)
private theorem part61_240 : Checked 61 240 48 := checked 61 240 48 (by decide +kernel)
private theorem part61_288 : Checked 61 288 48 := checked 61 288 48 (by decide +kernel)
private theorem part61_336 : Checked 61 336 48 := checked 61 336 48 (by decide +kernel)
private theorem part61_384 : Checked 61 384 17 := checked 61 384 17 (by decide +kernel)

private theorem line61 : Region 61 1 :=
  singleton 61 (merge 61 0 192 209 (merge 61 0 96 96 (merge 61 0 48 48 part61_0 part61_48) (merge 61 96 48 48 part61_96 part61_144)) (merge 61 192 96 113 (merge 61 192 48 48 part61_192 part61_240) (merge 61 288 48 65 part61_288 (merge 61 336 48 17 part61_336 part61_384))))

private theorem part62_0 : Checked 62 0 48 := checked 62 0 48 (by decide +kernel)
private theorem part62_48 : Checked 62 48 48 := checked 62 48 48 (by decide +kernel)
private theorem part62_96 : Checked 62 96 48 := checked 62 96 48 (by decide +kernel)
private theorem part62_144 : Checked 62 144 48 := checked 62 144 48 (by decide +kernel)
private theorem part62_192 : Checked 62 192 48 := checked 62 192 48 (by decide +kernel)
private theorem part62_240 : Checked 62 240 48 := checked 62 240 48 (by decide +kernel)
private theorem part62_288 : Checked 62 288 48 := checked 62 288 48 (by decide +kernel)
private theorem part62_336 : Checked 62 336 48 := checked 62 336 48 (by decide +kernel)
private theorem part62_384 : Checked 62 384 17 := checked 62 384 17 (by decide +kernel)

private theorem line62 : Region 62 1 :=
  singleton 62 (merge 62 0 192 209 (merge 62 0 96 96 (merge 62 0 48 48 part62_0 part62_48) (merge 62 96 48 48 part62_96 part62_144)) (merge 62 192 96 113 (merge 62 192 48 48 part62_192 part62_240) (merge 62 288 48 65 part62_288 (merge 62 336 48 17 part62_336 part62_384))))

private theorem part63_0 : Checked 63 0 48 := checked 63 0 48 (by decide +kernel)
private theorem part63_48 : Checked 63 48 48 := checked 63 48 48 (by decide +kernel)
private theorem part63_96 : Checked 63 96 48 := checked 63 96 48 (by decide +kernel)
private theorem part63_144 : Checked 63 144 48 := checked 63 144 48 (by decide +kernel)
private theorem part63_192 : Checked 63 192 48 := checked 63 192 48 (by decide +kernel)
private theorem part63_240 : Checked 63 240 48 := checked 63 240 48 (by decide +kernel)
private theorem part63_288 : Checked 63 288 48 := checked 63 288 48 (by decide +kernel)
private theorem part63_336 : Checked 63 336 48 := checked 63 336 48 (by decide +kernel)
private theorem part63_384 : Checked 63 384 17 := checked 63 384 17 (by decide +kernel)

private theorem line63 : Region 63 1 :=
  singleton 63 (merge 63 0 192 209 (merge 63 0 96 96 (merge 63 0 48 48 part63_0 part63_48) (merge 63 96 48 48 part63_96 part63_144)) (merge 63 192 96 113 (merge 63 192 48 48 part63_192 part63_240) (merge 63 288 48 65 part63_288 (merge 63 336 48 17 part63_336 part63_384))))

private theorem part64_0 : Checked 64 0 48 := checked 64 0 48 (by decide +kernel)
private theorem part64_48 : Checked 64 48 48 := checked 64 48 48 (by decide +kernel)
private theorem part64_96 : Checked 64 96 48 := checked 64 96 48 (by decide +kernel)
private theorem part64_144 : Checked 64 144 48 := checked 64 144 48 (by decide +kernel)
private theorem part64_192 : Checked 64 192 48 := checked 64 192 48 (by decide +kernel)
private theorem part64_240 : Checked 64 240 48 := checked 64 240 48 (by decide +kernel)
private theorem part64_288 : Checked 64 288 48 := checked 64 288 48 (by decide +kernel)
private theorem part64_336 : Checked 64 336 48 := checked 64 336 48 (by decide +kernel)
private theorem part64_384 : Checked 64 384 17 := checked 64 384 17 (by decide +kernel)

private theorem line64 : Region 64 1 :=
  singleton 64 (merge 64 0 192 209 (merge 64 0 96 96 (merge 64 0 48 48 part64_0 part64_48) (merge 64 96 48 48 part64_96 part64_144)) (merge 64 192 96 113 (merge 64 192 48 48 part64_192 part64_240) (merge 64 288 48 65 part64_288 (merge 64 336 48 17 part64_336 part64_384))))

private theorem part65_0 : Checked 65 0 48 := checked 65 0 48 (by decide +kernel)
private theorem part65_48 : Checked 65 48 48 := checked 65 48 48 (by decide +kernel)
private theorem part65_96 : Checked 65 96 48 := checked 65 96 48 (by decide +kernel)
private theorem part65_144 : Checked 65 144 48 := checked 65 144 48 (by decide +kernel)
private theorem part65_192 : Checked 65 192 48 := checked 65 192 48 (by decide +kernel)
private theorem part65_240 : Checked 65 240 48 := checked 65 240 48 (by decide +kernel)
private theorem part65_288 : Checked 65 288 48 := checked 65 288 48 (by decide +kernel)
private theorem part65_336 : Checked 65 336 48 := checked 65 336 48 (by decide +kernel)
private theorem part65_384 : Checked 65 384 17 := checked 65 384 17 (by decide +kernel)

private theorem line65 : Region 65 1 :=
  singleton 65 (merge 65 0 192 209 (merge 65 0 96 96 (merge 65 0 48 48 part65_0 part65_48) (merge 65 96 48 48 part65_96 part65_144)) (merge 65 192 96 113 (merge 65 192 48 48 part65_192 part65_240) (merge 65 288 48 65 part65_288 (merge 65 336 48 17 part65_336 part65_384))))

private theorem part66_0 : Checked 66 0 48 := checked 66 0 48 (by decide +kernel)
private theorem part66_48 : Checked 66 48 48 := checked 66 48 48 (by decide +kernel)
private theorem part66_96 : Checked 66 96 48 := checked 66 96 48 (by decide +kernel)
private theorem part66_144 : Checked 66 144 48 := checked 66 144 48 (by decide +kernel)
private theorem part66_192 : Checked 66 192 48 := checked 66 192 48 (by decide +kernel)
private theorem part66_240 : Checked 66 240 48 := checked 66 240 48 (by decide +kernel)
private theorem part66_288 : Checked 66 288 48 := checked 66 288 48 (by decide +kernel)
private theorem part66_336 : Checked 66 336 48 := checked 66 336 48 (by decide +kernel)
private theorem part66_384 : Checked 66 384 17 := checked 66 384 17 (by decide +kernel)

private theorem line66 : Region 66 1 :=
  singleton 66 (merge 66 0 192 209 (merge 66 0 96 96 (merge 66 0 48 48 part66_0 part66_48) (merge 66 96 48 48 part66_96 part66_144)) (merge 66 192 96 113 (merge 66 192 48 48 part66_192 part66_240) (merge 66 288 48 65 part66_288 (merge 66 336 48 17 part66_336 part66_384))))

private theorem part67_0 : Checked 67 0 48 := checked 67 0 48 (by decide +kernel)
private theorem part67_48 : Checked 67 48 48 := checked 67 48 48 (by decide +kernel)
private theorem part67_96 : Checked 67 96 48 := checked 67 96 48 (by decide +kernel)
private theorem part67_144 : Checked 67 144 48 := checked 67 144 48 (by decide +kernel)
private theorem part67_192 : Checked 67 192 48 := checked 67 192 48 (by decide +kernel)
private theorem part67_240 : Checked 67 240 48 := checked 67 240 48 (by decide +kernel)
private theorem part67_288 : Checked 67 288 48 := checked 67 288 48 (by decide +kernel)
private theorem part67_336 : Checked 67 336 48 := checked 67 336 48 (by decide +kernel)
private theorem part67_384 : Checked 67 384 17 := checked 67 384 17 (by decide +kernel)

private theorem line67 : Region 67 1 :=
  singleton 67 (merge 67 0 192 209 (merge 67 0 96 96 (merge 67 0 48 48 part67_0 part67_48) (merge 67 96 48 48 part67_96 part67_144)) (merge 67 192 96 113 (merge 67 192 48 48 part67_192 part67_240) (merge 67 288 48 65 part67_288 (merge 67 336 48 17 part67_336 part67_384))))

private theorem part68_0 : Checked 68 0 48 := checked 68 0 48 (by decide +kernel)
private theorem part68_48 : Checked 68 48 48 := checked 68 48 48 (by decide +kernel)
private theorem part68_96 : Checked 68 96 48 := checked 68 96 48 (by decide +kernel)
private theorem part68_144 : Checked 68 144 48 := checked 68 144 48 (by decide +kernel)
private theorem part68_192 : Checked 68 192 48 := checked 68 192 48 (by decide +kernel)
private theorem part68_240 : Checked 68 240 48 := checked 68 240 48 (by decide +kernel)
private theorem part68_288 : Checked 68 288 48 := checked 68 288 48 (by decide +kernel)
private theorem part68_336 : Checked 68 336 48 := checked 68 336 48 (by decide +kernel)
private theorem part68_384 : Checked 68 384 17 := checked 68 384 17 (by decide +kernel)

private theorem line68 : Region 68 1 :=
  singleton 68 (merge 68 0 192 209 (merge 68 0 96 96 (merge 68 0 48 48 part68_0 part68_48) (merge 68 96 48 48 part68_96 part68_144)) (merge 68 192 96 113 (merge 68 192 48 48 part68_192 part68_240) (merge 68 288 48 65 part68_288 (merge 68 336 48 17 part68_336 part68_384))))

private theorem part69_0 : Checked 69 0 48 := checked 69 0 48 (by decide +kernel)
private theorem part69_48 : Checked 69 48 48 := checked 69 48 48 (by decide +kernel)
private theorem part69_96 : Checked 69 96 48 := checked 69 96 48 (by decide +kernel)
private theorem part69_144 : Checked 69 144 48 := checked 69 144 48 (by decide +kernel)
private theorem part69_192 : Checked 69 192 48 := checked 69 192 48 (by decide +kernel)
private theorem part69_240 : Checked 69 240 48 := checked 69 240 48 (by decide +kernel)
private theorem part69_288 : Checked 69 288 48 := checked 69 288 48 (by decide +kernel)
private theorem part69_336 : Checked 69 336 48 := checked 69 336 48 (by decide +kernel)
private theorem part69_384 : Checked 69 384 17 := checked 69 384 17 (by decide +kernel)

private theorem line69 : Region 69 1 :=
  singleton 69 (merge 69 0 192 209 (merge 69 0 96 96 (merge 69 0 48 48 part69_0 part69_48) (merge 69 96 48 48 part69_96 part69_144)) (merge 69 192 96 113 (merge 69 192 48 48 part69_192 part69_240) (merge 69 288 48 65 part69_288 (merge 69 336 48 17 part69_336 part69_384))))

private theorem part70_0 : Checked 70 0 30 := checked 70 0 30 (by decide +kernel)
private theorem part70_30 : Checked 70 30 30 := checked 70 30 30 (by decide +kernel)
private theorem part70_60 : Checked 70 60 30 := checked 70 60 30 (by decide +kernel)
private theorem part70_90 : Checked 70 90 30 := checked 70 90 30 (by decide +kernel)
private theorem part70_120 : Checked 70 120 30 := checked 70 120 30 (by decide +kernel)
private theorem part70_150 : Checked 70 150 30 := checked 70 150 30 (by decide +kernel)
private theorem part70_180 : Checked 70 180 30 := checked 70 180 30 (by decide +kernel)
private theorem part70_210 : Checked 70 210 30 := checked 70 210 30 (by decide +kernel)
private theorem part70_240 : Checked 70 240 30 := checked 70 240 30 (by decide +kernel)
private theorem part70_270 : Checked 70 270 30 := checked 70 270 30 (by decide +kernel)
private theorem part70_300 : Checked 70 300 30 := checked 70 300 30 (by decide +kernel)
private theorem part70_330 : Checked 70 330 30 := checked 70 330 30 (by decide +kernel)
private theorem part70_360 : Checked 70 360 30 := checked 70 360 30 (by decide +kernel)
private theorem part70_390 : Checked 70 390 11 := checked 70 390 11 (by decide +kernel)

private theorem line70 : Region 70 1 :=
  singleton 70 (merge 70 0 210 191 (merge 70 0 90 120 (merge 70 0 30 60 part70_0 (merge 70 30 30 30 part70_30 part70_60)) (merge 70 90 60 60 (merge 70 90 30 30 part70_90 part70_120) (merge 70 150 30 30 part70_150 part70_180))) (merge 70 210 90 101 (merge 70 210 30 60 part70_210 (merge 70 240 30 30 part70_240 part70_270)) (merge 70 300 60 41 (merge 70 300 30 30 part70_300 part70_330) (merge 70 360 30 11 part70_360 part70_390))))

theorem Block01 : Region 50 21 :=
  (combine 50 10 11 (combine 50 5 5 (combine 50 2 3 (combine 50 1 1 line50 line51) (combine 52 1 2 line52 (combine 53 1 1 line53 line54))) (combine 55 2 3 (combine 55 1 1 line55 line56) (combine 57 1 2 line57 (combine 58 1 1 line58 line59)))) (combine 60 5 6 (combine 60 2 3 (combine 60 1 1 line60 line61) (combine 62 1 2 line62 (combine 63 1 1 line63 line64))) (combine 65 3 3 (combine 65 1 2 line65 (combine 66 1 1 line66 line67)) (combine 68 1 2 line68 (combine 69 1 1 line69 line70)))))

end XorOpenProblems.PriceTable
