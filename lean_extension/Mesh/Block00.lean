module
public import MeshBands

@[expose] public section
namespace XorOpenProblems.PriceTable

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem part0_0 : Checked 0 0 100 := checked 0 0 100 (by decide +kernel)
private theorem part0_100 : Checked 0 100 100 := checked 0 100 100 (by decide +kernel)
private theorem part0_200 : Checked 0 200 100 := checked 0 200 100 (by decide +kernel)
private theorem part0_300 : Checked 0 300 100 := checked 0 300 100 (by decide +kernel)
private theorem part0_400 : Checked 0 400 1 := checked 0 400 1 (by decide +kernel)

private theorem line0 : Region 0 1 :=
  singleton 0 (merge 0 0 200 201 (merge 0 0 100 100 part0_0 part0_100) (merge 0 200 100 101 part0_200 (merge 0 300 100 1 part0_300 part0_400)))

private theorem part1_0 : Checked 1 0 100 := checked 1 0 100 (by decide +kernel)
private theorem part1_100 : Checked 1 100 100 := checked 1 100 100 (by decide +kernel)
private theorem part1_200 : Checked 1 200 100 := checked 1 200 100 (by decide +kernel)
private theorem part1_300 : Checked 1 300 100 := checked 1 300 100 (by decide +kernel)
private theorem part1_400 : Checked 1 400 1 := checked 1 400 1 (by decide +kernel)

private theorem line1 : Region 1 1 :=
  singleton 1 (merge 1 0 200 201 (merge 1 0 100 100 part1_0 part1_100) (merge 1 200 100 101 part1_200 (merge 1 300 100 1 part1_300 part1_400)))

private theorem part2_0 : Checked 2 0 100 := checked 2 0 100 (by decide +kernel)
private theorem part2_100 : Checked 2 100 100 := checked 2 100 100 (by decide +kernel)
private theorem part2_200 : Checked 2 200 100 := checked 2 200 100 (by decide +kernel)
private theorem part2_300 : Checked 2 300 100 := checked 2 300 100 (by decide +kernel)
private theorem part2_400 : Checked 2 400 1 := checked 2 400 1 (by decide +kernel)

private theorem line2 : Region 2 1 :=
  singleton 2 (merge 2 0 200 201 (merge 2 0 100 100 part2_0 part2_100) (merge 2 200 100 101 part2_200 (merge 2 300 100 1 part2_300 part2_400)))

private theorem part3_0 : Checked 3 0 100 := checked 3 0 100 (by decide +kernel)
private theorem part3_100 : Checked 3 100 100 := checked 3 100 100 (by decide +kernel)
private theorem part3_200 : Checked 3 200 100 := checked 3 200 100 (by decide +kernel)
private theorem part3_300 : Checked 3 300 100 := checked 3 300 100 (by decide +kernel)
private theorem part3_400 : Checked 3 400 1 := checked 3 400 1 (by decide +kernel)

private theorem line3 : Region 3 1 :=
  singleton 3 (merge 3 0 200 201 (merge 3 0 100 100 part3_0 part3_100) (merge 3 200 100 101 part3_200 (merge 3 300 100 1 part3_300 part3_400)))

private theorem part4_0 : Checked 4 0 100 := checked 4 0 100 (by decide +kernel)
private theorem part4_100 : Checked 4 100 100 := checked 4 100 100 (by decide +kernel)
private theorem part4_200 : Checked 4 200 100 := checked 4 200 100 (by decide +kernel)
private theorem part4_300 : Checked 4 300 100 := checked 4 300 100 (by decide +kernel)
private theorem part4_400 : Checked 4 400 1 := checked 4 400 1 (by decide +kernel)

private theorem line4 : Region 4 1 :=
  singleton 4 (merge 4 0 200 201 (merge 4 0 100 100 part4_0 part4_100) (merge 4 200 100 101 part4_200 (merge 4 300 100 1 part4_300 part4_400)))

private theorem part5_0 : Checked 5 0 100 := checked 5 0 100 (by decide +kernel)
private theorem part5_100 : Checked 5 100 100 := checked 5 100 100 (by decide +kernel)
private theorem part5_200 : Checked 5 200 100 := checked 5 200 100 (by decide +kernel)
private theorem part5_300 : Checked 5 300 100 := checked 5 300 100 (by decide +kernel)
private theorem part5_400 : Checked 5 400 1 := checked 5 400 1 (by decide +kernel)

private theorem line5 : Region 5 1 :=
  singleton 5 (merge 5 0 200 201 (merge 5 0 100 100 part5_0 part5_100) (merge 5 200 100 101 part5_200 (merge 5 300 100 1 part5_300 part5_400)))

private theorem part6_0 : Checked 6 0 100 := checked 6 0 100 (by decide +kernel)
private theorem part6_100 : Checked 6 100 100 := checked 6 100 100 (by decide +kernel)
private theorem part6_200 : Checked 6 200 100 := checked 6 200 100 (by decide +kernel)
private theorem part6_300 : Checked 6 300 100 := checked 6 300 100 (by decide +kernel)
private theorem part6_400 : Checked 6 400 1 := checked 6 400 1 (by decide +kernel)

private theorem line6 : Region 6 1 :=
  singleton 6 (merge 6 0 200 201 (merge 6 0 100 100 part6_0 part6_100) (merge 6 200 100 101 part6_200 (merge 6 300 100 1 part6_300 part6_400)))

private theorem part7_0 : Checked 7 0 100 := checked 7 0 100 (by decide +kernel)
private theorem part7_100 : Checked 7 100 100 := checked 7 100 100 (by decide +kernel)
private theorem part7_200 : Checked 7 200 100 := checked 7 200 100 (by decide +kernel)
private theorem part7_300 : Checked 7 300 100 := checked 7 300 100 (by decide +kernel)
private theorem part7_400 : Checked 7 400 1 := checked 7 400 1 (by decide +kernel)

private theorem line7 : Region 7 1 :=
  singleton 7 (merge 7 0 200 201 (merge 7 0 100 100 part7_0 part7_100) (merge 7 200 100 101 part7_200 (merge 7 300 100 1 part7_300 part7_400)))

private theorem part8_0 : Checked 8 0 100 := checked 8 0 100 (by decide +kernel)
private theorem part8_100 : Checked 8 100 100 := checked 8 100 100 (by decide +kernel)
private theorem part8_200 : Checked 8 200 100 := checked 8 200 100 (by decide +kernel)
private theorem part8_300 : Checked 8 300 100 := checked 8 300 100 (by decide +kernel)
private theorem part8_400 : Checked 8 400 1 := checked 8 400 1 (by decide +kernel)

private theorem line8 : Region 8 1 :=
  singleton 8 (merge 8 0 200 201 (merge 8 0 100 100 part8_0 part8_100) (merge 8 200 100 101 part8_200 (merge 8 300 100 1 part8_300 part8_400)))

private theorem part9_0 : Checked 9 0 100 := checked 9 0 100 (by decide +kernel)
private theorem part9_100 : Checked 9 100 100 := checked 9 100 100 (by decide +kernel)
private theorem part9_200 : Checked 9 200 100 := checked 9 200 100 (by decide +kernel)
private theorem part9_300 : Checked 9 300 100 := checked 9 300 100 (by decide +kernel)
private theorem part9_400 : Checked 9 400 1 := checked 9 400 1 (by decide +kernel)

private theorem line9 : Region 9 1 :=
  singleton 9 (merge 9 0 200 201 (merge 9 0 100 100 part9_0 part9_100) (merge 9 200 100 101 part9_200 (merge 9 300 100 1 part9_300 part9_400)))

private theorem part10_0 : Checked 10 0 100 := checked 10 0 100 (by decide +kernel)
private theorem part10_100 : Checked 10 100 100 := checked 10 100 100 (by decide +kernel)
private theorem part10_200 : Checked 10 200 100 := checked 10 200 100 (by decide +kernel)
private theorem part10_300 : Checked 10 300 100 := checked 10 300 100 (by decide +kernel)
private theorem part10_400 : Checked 10 400 1 := checked 10 400 1 (by decide +kernel)

private theorem line10 : Region 10 1 :=
  singleton 10 (merge 10 0 200 201 (merge 10 0 100 100 part10_0 part10_100) (merge 10 200 100 101 part10_200 (merge 10 300 100 1 part10_300 part10_400)))

private theorem part11_0 : Checked 11 0 100 := checked 11 0 100 (by decide +kernel)
private theorem part11_100 : Checked 11 100 100 := checked 11 100 100 (by decide +kernel)
private theorem part11_200 : Checked 11 200 100 := checked 11 200 100 (by decide +kernel)
private theorem part11_300 : Checked 11 300 100 := checked 11 300 100 (by decide +kernel)
private theorem part11_400 : Checked 11 400 1 := checked 11 400 1 (by decide +kernel)

private theorem line11 : Region 11 1 :=
  singleton 11 (merge 11 0 200 201 (merge 11 0 100 100 part11_0 part11_100) (merge 11 200 100 101 part11_200 (merge 11 300 100 1 part11_300 part11_400)))

private theorem part12_0 : Checked 12 0 100 := checked 12 0 100 (by decide +kernel)
private theorem part12_100 : Checked 12 100 100 := checked 12 100 100 (by decide +kernel)
private theorem part12_200 : Checked 12 200 100 := checked 12 200 100 (by decide +kernel)
private theorem part12_300 : Checked 12 300 100 := checked 12 300 100 (by decide +kernel)
private theorem part12_400 : Checked 12 400 1 := checked 12 400 1 (by decide +kernel)

private theorem line12 : Region 12 1 :=
  singleton 12 (merge 12 0 200 201 (merge 12 0 100 100 part12_0 part12_100) (merge 12 200 100 101 part12_200 (merge 12 300 100 1 part12_300 part12_400)))

private theorem part13_0 : Checked 13 0 100 := checked 13 0 100 (by decide +kernel)
private theorem part13_100 : Checked 13 100 100 := checked 13 100 100 (by decide +kernel)
private theorem part13_200 : Checked 13 200 100 := checked 13 200 100 (by decide +kernel)
private theorem part13_300 : Checked 13 300 100 := checked 13 300 100 (by decide +kernel)
private theorem part13_400 : Checked 13 400 1 := checked 13 400 1 (by decide +kernel)

private theorem line13 : Region 13 1 :=
  singleton 13 (merge 13 0 200 201 (merge 13 0 100 100 part13_0 part13_100) (merge 13 200 100 101 part13_200 (merge 13 300 100 1 part13_300 part13_400)))

private theorem part14_0 : Checked 14 0 100 := checked 14 0 100 (by decide +kernel)
private theorem part14_100 : Checked 14 100 100 := checked 14 100 100 (by decide +kernel)
private theorem part14_200 : Checked 14 200 100 := checked 14 200 100 (by decide +kernel)
private theorem part14_300 : Checked 14 300 100 := checked 14 300 100 (by decide +kernel)
private theorem part14_400 : Checked 14 400 1 := checked 14 400 1 (by decide +kernel)

private theorem line14 : Region 14 1 :=
  singleton 14 (merge 14 0 200 201 (merge 14 0 100 100 part14_0 part14_100) (merge 14 200 100 101 part14_200 (merge 14 300 100 1 part14_300 part14_400)))

private theorem part15_0 : Checked 15 0 100 := checked 15 0 100 (by decide +kernel)
private theorem part15_100 : Checked 15 100 100 := checked 15 100 100 (by decide +kernel)
private theorem part15_200 : Checked 15 200 100 := checked 15 200 100 (by decide +kernel)
private theorem part15_300 : Checked 15 300 100 := checked 15 300 100 (by decide +kernel)
private theorem part15_400 : Checked 15 400 1 := checked 15 400 1 (by decide +kernel)

private theorem line15 : Region 15 1 :=
  singleton 15 (merge 15 0 200 201 (merge 15 0 100 100 part15_0 part15_100) (merge 15 200 100 101 part15_200 (merge 15 300 100 1 part15_300 part15_400)))

private theorem part16_0 : Checked 16 0 100 := checked 16 0 100 (by decide +kernel)
private theorem part16_100 : Checked 16 100 100 := checked 16 100 100 (by decide +kernel)
private theorem part16_200 : Checked 16 200 100 := checked 16 200 100 (by decide +kernel)
private theorem part16_300 : Checked 16 300 100 := checked 16 300 100 (by decide +kernel)
private theorem part16_400 : Checked 16 400 1 := checked 16 400 1 (by decide +kernel)

private theorem line16 : Region 16 1 :=
  singleton 16 (merge 16 0 200 201 (merge 16 0 100 100 part16_0 part16_100) (merge 16 200 100 101 part16_200 (merge 16 300 100 1 part16_300 part16_400)))

private theorem part17_0 : Checked 17 0 100 := checked 17 0 100 (by decide +kernel)
private theorem part17_100 : Checked 17 100 100 := checked 17 100 100 (by decide +kernel)
private theorem part17_200 : Checked 17 200 100 := checked 17 200 100 (by decide +kernel)
private theorem part17_300 : Checked 17 300 100 := checked 17 300 100 (by decide +kernel)
private theorem part17_400 : Checked 17 400 1 := checked 17 400 1 (by decide +kernel)

private theorem line17 : Region 17 1 :=
  singleton 17 (merge 17 0 200 201 (merge 17 0 100 100 part17_0 part17_100) (merge 17 200 100 101 part17_200 (merge 17 300 100 1 part17_300 part17_400)))

private theorem part18_0 : Checked 18 0 100 := checked 18 0 100 (by decide +kernel)
private theorem part18_100 : Checked 18 100 100 := checked 18 100 100 (by decide +kernel)
private theorem part18_200 : Checked 18 200 100 := checked 18 200 100 (by decide +kernel)
private theorem part18_300 : Checked 18 300 100 := checked 18 300 100 (by decide +kernel)
private theorem part18_400 : Checked 18 400 1 := checked 18 400 1 (by decide +kernel)

private theorem line18 : Region 18 1 :=
  singleton 18 (merge 18 0 200 201 (merge 18 0 100 100 part18_0 part18_100) (merge 18 200 100 101 part18_200 (merge 18 300 100 1 part18_300 part18_400)))

private theorem part19_0 : Checked 19 0 100 := checked 19 0 100 (by decide +kernel)
private theorem part19_100 : Checked 19 100 100 := checked 19 100 100 (by decide +kernel)
private theorem part19_200 : Checked 19 200 100 := checked 19 200 100 (by decide +kernel)
private theorem part19_300 : Checked 19 300 100 := checked 19 300 100 (by decide +kernel)
private theorem part19_400 : Checked 19 400 1 := checked 19 400 1 (by decide +kernel)

private theorem line19 : Region 19 1 :=
  singleton 19 (merge 19 0 200 201 (merge 19 0 100 100 part19_0 part19_100) (merge 19 200 100 101 part19_200 (merge 19 300 100 1 part19_300 part19_400)))

private theorem part20_0 : Checked 20 0 80 := checked 20 0 80 (by decide +kernel)
private theorem part20_80 : Checked 20 80 80 := checked 20 80 80 (by decide +kernel)
private theorem part20_160 : Checked 20 160 80 := checked 20 160 80 (by decide +kernel)
private theorem part20_240 : Checked 20 240 80 := checked 20 240 80 (by decide +kernel)
private theorem part20_320 : Checked 20 320 80 := checked 20 320 80 (by decide +kernel)
private theorem part20_400 : Checked 20 400 1 := checked 20 400 1 (by decide +kernel)

private theorem line20 : Region 20 1 :=
  singleton 20 (merge 20 0 240 161 (merge 20 0 80 160 part20_0 (merge 20 80 80 80 part20_80 part20_160)) (merge 20 240 80 81 part20_240 (merge 20 320 80 1 part20_320 part20_400)))

private theorem part21_0 : Checked 21 0 80 := checked 21 0 80 (by decide +kernel)
private theorem part21_80 : Checked 21 80 80 := checked 21 80 80 (by decide +kernel)
private theorem part21_160 : Checked 21 160 80 := checked 21 160 80 (by decide +kernel)
private theorem part21_240 : Checked 21 240 80 := checked 21 240 80 (by decide +kernel)
private theorem part21_320 : Checked 21 320 80 := checked 21 320 80 (by decide +kernel)
private theorem part21_400 : Checked 21 400 1 := checked 21 400 1 (by decide +kernel)

private theorem line21 : Region 21 1 :=
  singleton 21 (merge 21 0 240 161 (merge 21 0 80 160 part21_0 (merge 21 80 80 80 part21_80 part21_160)) (merge 21 240 80 81 part21_240 (merge 21 320 80 1 part21_320 part21_400)))

private theorem part22_0 : Checked 22 0 80 := checked 22 0 80 (by decide +kernel)
private theorem part22_80 : Checked 22 80 80 := checked 22 80 80 (by decide +kernel)
private theorem part22_160 : Checked 22 160 80 := checked 22 160 80 (by decide +kernel)
private theorem part22_240 : Checked 22 240 80 := checked 22 240 80 (by decide +kernel)
private theorem part22_320 : Checked 22 320 80 := checked 22 320 80 (by decide +kernel)
private theorem part22_400 : Checked 22 400 1 := checked 22 400 1 (by decide +kernel)

private theorem line22 : Region 22 1 :=
  singleton 22 (merge 22 0 240 161 (merge 22 0 80 160 part22_0 (merge 22 80 80 80 part22_80 part22_160)) (merge 22 240 80 81 part22_240 (merge 22 320 80 1 part22_320 part22_400)))

private theorem part23_0 : Checked 23 0 80 := checked 23 0 80 (by decide +kernel)
private theorem part23_80 : Checked 23 80 80 := checked 23 80 80 (by decide +kernel)
private theorem part23_160 : Checked 23 160 80 := checked 23 160 80 (by decide +kernel)
private theorem part23_240 : Checked 23 240 80 := checked 23 240 80 (by decide +kernel)
private theorem part23_320 : Checked 23 320 80 := checked 23 320 80 (by decide +kernel)
private theorem part23_400 : Checked 23 400 1 := checked 23 400 1 (by decide +kernel)

private theorem line23 : Region 23 1 :=
  singleton 23 (merge 23 0 240 161 (merge 23 0 80 160 part23_0 (merge 23 80 80 80 part23_80 part23_160)) (merge 23 240 80 81 part23_240 (merge 23 320 80 1 part23_320 part23_400)))

private theorem part24_0 : Checked 24 0 80 := checked 24 0 80 (by decide +kernel)
private theorem part24_80 : Checked 24 80 80 := checked 24 80 80 (by decide +kernel)
private theorem part24_160 : Checked 24 160 80 := checked 24 160 80 (by decide +kernel)
private theorem part24_240 : Checked 24 240 80 := checked 24 240 80 (by decide +kernel)
private theorem part24_320 : Checked 24 320 80 := checked 24 320 80 (by decide +kernel)
private theorem part24_400 : Checked 24 400 1 := checked 24 400 1 (by decide +kernel)

private theorem line24 : Region 24 1 :=
  singleton 24 (merge 24 0 240 161 (merge 24 0 80 160 part24_0 (merge 24 80 80 80 part24_80 part24_160)) (merge 24 240 80 81 part24_240 (merge 24 320 80 1 part24_320 part24_400)))

private theorem part25_0 : Checked 25 0 80 := checked 25 0 80 (by decide +kernel)
private theorem part25_80 : Checked 25 80 80 := checked 25 80 80 (by decide +kernel)
private theorem part25_160 : Checked 25 160 80 := checked 25 160 80 (by decide +kernel)
private theorem part25_240 : Checked 25 240 80 := checked 25 240 80 (by decide +kernel)
private theorem part25_320 : Checked 25 320 80 := checked 25 320 80 (by decide +kernel)
private theorem part25_400 : Checked 25 400 1 := checked 25 400 1 (by decide +kernel)

private theorem line25 : Region 25 1 :=
  singleton 25 (merge 25 0 240 161 (merge 25 0 80 160 part25_0 (merge 25 80 80 80 part25_80 part25_160)) (merge 25 240 80 81 part25_240 (merge 25 320 80 1 part25_320 part25_400)))

private theorem part26_0 : Checked 26 0 80 := checked 26 0 80 (by decide +kernel)
private theorem part26_80 : Checked 26 80 80 := checked 26 80 80 (by decide +kernel)
private theorem part26_160 : Checked 26 160 80 := checked 26 160 80 (by decide +kernel)
private theorem part26_240 : Checked 26 240 80 := checked 26 240 80 (by decide +kernel)
private theorem part26_320 : Checked 26 320 80 := checked 26 320 80 (by decide +kernel)
private theorem part26_400 : Checked 26 400 1 := checked 26 400 1 (by decide +kernel)

private theorem line26 : Region 26 1 :=
  singleton 26 (merge 26 0 240 161 (merge 26 0 80 160 part26_0 (merge 26 80 80 80 part26_80 part26_160)) (merge 26 240 80 81 part26_240 (merge 26 320 80 1 part26_320 part26_400)))

private theorem part27_0 : Checked 27 0 80 := checked 27 0 80 (by decide +kernel)
private theorem part27_80 : Checked 27 80 80 := checked 27 80 80 (by decide +kernel)
private theorem part27_160 : Checked 27 160 80 := checked 27 160 80 (by decide +kernel)
private theorem part27_240 : Checked 27 240 80 := checked 27 240 80 (by decide +kernel)
private theorem part27_320 : Checked 27 320 80 := checked 27 320 80 (by decide +kernel)
private theorem part27_400 : Checked 27 400 1 := checked 27 400 1 (by decide +kernel)

private theorem line27 : Region 27 1 :=
  singleton 27 (merge 27 0 240 161 (merge 27 0 80 160 part27_0 (merge 27 80 80 80 part27_80 part27_160)) (merge 27 240 80 81 part27_240 (merge 27 320 80 1 part27_320 part27_400)))

private theorem part28_0 : Checked 28 0 80 := checked 28 0 80 (by decide +kernel)
private theorem part28_80 : Checked 28 80 80 := checked 28 80 80 (by decide +kernel)
private theorem part28_160 : Checked 28 160 80 := checked 28 160 80 (by decide +kernel)
private theorem part28_240 : Checked 28 240 80 := checked 28 240 80 (by decide +kernel)
private theorem part28_320 : Checked 28 320 80 := checked 28 320 80 (by decide +kernel)
private theorem part28_400 : Checked 28 400 1 := checked 28 400 1 (by decide +kernel)

private theorem line28 : Region 28 1 :=
  singleton 28 (merge 28 0 240 161 (merge 28 0 80 160 part28_0 (merge 28 80 80 80 part28_80 part28_160)) (merge 28 240 80 81 part28_240 (merge 28 320 80 1 part28_320 part28_400)))

private theorem part29_0 : Checked 29 0 80 := checked 29 0 80 (by decide +kernel)
private theorem part29_80 : Checked 29 80 80 := checked 29 80 80 (by decide +kernel)
private theorem part29_160 : Checked 29 160 80 := checked 29 160 80 (by decide +kernel)
private theorem part29_240 : Checked 29 240 80 := checked 29 240 80 (by decide +kernel)
private theorem part29_320 : Checked 29 320 80 := checked 29 320 80 (by decide +kernel)
private theorem part29_400 : Checked 29 400 1 := checked 29 400 1 (by decide +kernel)

private theorem line29 : Region 29 1 :=
  singleton 29 (merge 29 0 240 161 (merge 29 0 80 160 part29_0 (merge 29 80 80 80 part29_80 part29_160)) (merge 29 240 80 81 part29_240 (merge 29 320 80 1 part29_320 part29_400)))

private theorem part30_0 : Checked 30 0 80 := checked 30 0 80 (by decide +kernel)
private theorem part30_80 : Checked 30 80 80 := checked 30 80 80 (by decide +kernel)
private theorem part30_160 : Checked 30 160 80 := checked 30 160 80 (by decide +kernel)
private theorem part30_240 : Checked 30 240 80 := checked 30 240 80 (by decide +kernel)
private theorem part30_320 : Checked 30 320 80 := checked 30 320 80 (by decide +kernel)
private theorem part30_400 : Checked 30 400 1 := checked 30 400 1 (by decide +kernel)

private theorem line30 : Region 30 1 :=
  singleton 30 (merge 30 0 240 161 (merge 30 0 80 160 part30_0 (merge 30 80 80 80 part30_80 part30_160)) (merge 30 240 80 81 part30_240 (merge 30 320 80 1 part30_320 part30_400)))

private theorem part31_0 : Checked 31 0 80 := checked 31 0 80 (by decide +kernel)
private theorem part31_80 : Checked 31 80 80 := checked 31 80 80 (by decide +kernel)
private theorem part31_160 : Checked 31 160 80 := checked 31 160 80 (by decide +kernel)
private theorem part31_240 : Checked 31 240 80 := checked 31 240 80 (by decide +kernel)
private theorem part31_320 : Checked 31 320 80 := checked 31 320 80 (by decide +kernel)
private theorem part31_400 : Checked 31 400 1 := checked 31 400 1 (by decide +kernel)

private theorem line31 : Region 31 1 :=
  singleton 31 (merge 31 0 240 161 (merge 31 0 80 160 part31_0 (merge 31 80 80 80 part31_80 part31_160)) (merge 31 240 80 81 part31_240 (merge 31 320 80 1 part31_320 part31_400)))

private theorem part32_0 : Checked 32 0 80 := checked 32 0 80 (by decide +kernel)
private theorem part32_80 : Checked 32 80 80 := checked 32 80 80 (by decide +kernel)
private theorem part32_160 : Checked 32 160 80 := checked 32 160 80 (by decide +kernel)
private theorem part32_240 : Checked 32 240 80 := checked 32 240 80 (by decide +kernel)
private theorem part32_320 : Checked 32 320 80 := checked 32 320 80 (by decide +kernel)
private theorem part32_400 : Checked 32 400 1 := checked 32 400 1 (by decide +kernel)

private theorem line32 : Region 32 1 :=
  singleton 32 (merge 32 0 240 161 (merge 32 0 80 160 part32_0 (merge 32 80 80 80 part32_80 part32_160)) (merge 32 240 80 81 part32_240 (merge 32 320 80 1 part32_320 part32_400)))

private theorem part33_0 : Checked 33 0 80 := checked 33 0 80 (by decide +kernel)
private theorem part33_80 : Checked 33 80 80 := checked 33 80 80 (by decide +kernel)
private theorem part33_160 : Checked 33 160 80 := checked 33 160 80 (by decide +kernel)
private theorem part33_240 : Checked 33 240 80 := checked 33 240 80 (by decide +kernel)
private theorem part33_320 : Checked 33 320 80 := checked 33 320 80 (by decide +kernel)
private theorem part33_400 : Checked 33 400 1 := checked 33 400 1 (by decide +kernel)

private theorem line33 : Region 33 1 :=
  singleton 33 (merge 33 0 240 161 (merge 33 0 80 160 part33_0 (merge 33 80 80 80 part33_80 part33_160)) (merge 33 240 80 81 part33_240 (merge 33 320 80 1 part33_320 part33_400)))

private theorem part34_0 : Checked 34 0 80 := checked 34 0 80 (by decide +kernel)
private theorem part34_80 : Checked 34 80 80 := checked 34 80 80 (by decide +kernel)
private theorem part34_160 : Checked 34 160 80 := checked 34 160 80 (by decide +kernel)
private theorem part34_240 : Checked 34 240 80 := checked 34 240 80 (by decide +kernel)
private theorem part34_320 : Checked 34 320 80 := checked 34 320 80 (by decide +kernel)
private theorem part34_400 : Checked 34 400 1 := checked 34 400 1 (by decide +kernel)

private theorem line34 : Region 34 1 :=
  singleton 34 (merge 34 0 240 161 (merge 34 0 80 160 part34_0 (merge 34 80 80 80 part34_80 part34_160)) (merge 34 240 80 81 part34_240 (merge 34 320 80 1 part34_320 part34_400)))

private theorem part35_0 : Checked 35 0 80 := checked 35 0 80 (by decide +kernel)
private theorem part35_80 : Checked 35 80 80 := checked 35 80 80 (by decide +kernel)
private theorem part35_160 : Checked 35 160 80 := checked 35 160 80 (by decide +kernel)
private theorem part35_240 : Checked 35 240 80 := checked 35 240 80 (by decide +kernel)
private theorem part35_320 : Checked 35 320 80 := checked 35 320 80 (by decide +kernel)
private theorem part35_400 : Checked 35 400 1 := checked 35 400 1 (by decide +kernel)

private theorem line35 : Region 35 1 :=
  singleton 35 (merge 35 0 240 161 (merge 35 0 80 160 part35_0 (merge 35 80 80 80 part35_80 part35_160)) (merge 35 240 80 81 part35_240 (merge 35 320 80 1 part35_320 part35_400)))

private theorem part36_0 : Checked 36 0 80 := checked 36 0 80 (by decide +kernel)
private theorem part36_80 : Checked 36 80 80 := checked 36 80 80 (by decide +kernel)
private theorem part36_160 : Checked 36 160 80 := checked 36 160 80 (by decide +kernel)
private theorem part36_240 : Checked 36 240 80 := checked 36 240 80 (by decide +kernel)
private theorem part36_320 : Checked 36 320 80 := checked 36 320 80 (by decide +kernel)
private theorem part36_400 : Checked 36 400 1 := checked 36 400 1 (by decide +kernel)

private theorem line36 : Region 36 1 :=
  singleton 36 (merge 36 0 240 161 (merge 36 0 80 160 part36_0 (merge 36 80 80 80 part36_80 part36_160)) (merge 36 240 80 81 part36_240 (merge 36 320 80 1 part36_320 part36_400)))

private theorem part37_0 : Checked 37 0 80 := checked 37 0 80 (by decide +kernel)
private theorem part37_80 : Checked 37 80 80 := checked 37 80 80 (by decide +kernel)
private theorem part37_160 : Checked 37 160 80 := checked 37 160 80 (by decide +kernel)
private theorem part37_240 : Checked 37 240 80 := checked 37 240 80 (by decide +kernel)
private theorem part37_320 : Checked 37 320 80 := checked 37 320 80 (by decide +kernel)
private theorem part37_400 : Checked 37 400 1 := checked 37 400 1 (by decide +kernel)

private theorem line37 : Region 37 1 :=
  singleton 37 (merge 37 0 240 161 (merge 37 0 80 160 part37_0 (merge 37 80 80 80 part37_80 part37_160)) (merge 37 240 80 81 part37_240 (merge 37 320 80 1 part37_320 part37_400)))

private theorem part38_0 : Checked 38 0 80 := checked 38 0 80 (by decide +kernel)
private theorem part38_80 : Checked 38 80 80 := checked 38 80 80 (by decide +kernel)
private theorem part38_160 : Checked 38 160 80 := checked 38 160 80 (by decide +kernel)
private theorem part38_240 : Checked 38 240 80 := checked 38 240 80 (by decide +kernel)
private theorem part38_320 : Checked 38 320 80 := checked 38 320 80 (by decide +kernel)
private theorem part38_400 : Checked 38 400 1 := checked 38 400 1 (by decide +kernel)

private theorem line38 : Region 38 1 :=
  singleton 38 (merge 38 0 240 161 (merge 38 0 80 160 part38_0 (merge 38 80 80 80 part38_80 part38_160)) (merge 38 240 80 81 part38_240 (merge 38 320 80 1 part38_320 part38_400)))

private theorem part39_0 : Checked 39 0 80 := checked 39 0 80 (by decide +kernel)
private theorem part39_80 : Checked 39 80 80 := checked 39 80 80 (by decide +kernel)
private theorem part39_160 : Checked 39 160 80 := checked 39 160 80 (by decide +kernel)
private theorem part39_240 : Checked 39 240 80 := checked 39 240 80 (by decide +kernel)
private theorem part39_320 : Checked 39 320 80 := checked 39 320 80 (by decide +kernel)
private theorem part39_400 : Checked 39 400 1 := checked 39 400 1 (by decide +kernel)

private theorem line39 : Region 39 1 :=
  singleton 39 (merge 39 0 240 161 (merge 39 0 80 160 part39_0 (merge 39 80 80 80 part39_80 part39_160)) (merge 39 240 80 81 part39_240 (merge 39 320 80 1 part39_320 part39_400)))

private theorem part40_0 : Checked 40 0 48 := checked 40 0 48 (by decide +kernel)
private theorem part40_48 : Checked 40 48 48 := checked 40 48 48 (by decide +kernel)
private theorem part40_96 : Checked 40 96 48 := checked 40 96 48 (by decide +kernel)
private theorem part40_144 : Checked 40 144 48 := checked 40 144 48 (by decide +kernel)
private theorem part40_192 : Checked 40 192 48 := checked 40 192 48 (by decide +kernel)
private theorem part40_240 : Checked 40 240 48 := checked 40 240 48 (by decide +kernel)
private theorem part40_288 : Checked 40 288 48 := checked 40 288 48 (by decide +kernel)
private theorem part40_336 : Checked 40 336 48 := checked 40 336 48 (by decide +kernel)
private theorem part40_384 : Checked 40 384 17 := checked 40 384 17 (by decide +kernel)

private theorem line40 : Region 40 1 :=
  singleton 40 (merge 40 0 192 209 (merge 40 0 96 96 (merge 40 0 48 48 part40_0 part40_48) (merge 40 96 48 48 part40_96 part40_144)) (merge 40 192 96 113 (merge 40 192 48 48 part40_192 part40_240) (merge 40 288 48 65 part40_288 (merge 40 336 48 17 part40_336 part40_384))))

private theorem part41_0 : Checked 41 0 48 := checked 41 0 48 (by decide +kernel)
private theorem part41_48 : Checked 41 48 48 := checked 41 48 48 (by decide +kernel)
private theorem part41_96 : Checked 41 96 48 := checked 41 96 48 (by decide +kernel)
private theorem part41_144 : Checked 41 144 48 := checked 41 144 48 (by decide +kernel)
private theorem part41_192 : Checked 41 192 48 := checked 41 192 48 (by decide +kernel)
private theorem part41_240 : Checked 41 240 48 := checked 41 240 48 (by decide +kernel)
private theorem part41_288 : Checked 41 288 48 := checked 41 288 48 (by decide +kernel)
private theorem part41_336 : Checked 41 336 48 := checked 41 336 48 (by decide +kernel)
private theorem part41_384 : Checked 41 384 17 := checked 41 384 17 (by decide +kernel)

private theorem line41 : Region 41 1 :=
  singleton 41 (merge 41 0 192 209 (merge 41 0 96 96 (merge 41 0 48 48 part41_0 part41_48) (merge 41 96 48 48 part41_96 part41_144)) (merge 41 192 96 113 (merge 41 192 48 48 part41_192 part41_240) (merge 41 288 48 65 part41_288 (merge 41 336 48 17 part41_336 part41_384))))

private theorem part42_0 : Checked 42 0 48 := checked 42 0 48 (by decide +kernel)
private theorem part42_48 : Checked 42 48 48 := checked 42 48 48 (by decide +kernel)
private theorem part42_96 : Checked 42 96 48 := checked 42 96 48 (by decide +kernel)
private theorem part42_144 : Checked 42 144 48 := checked 42 144 48 (by decide +kernel)
private theorem part42_192 : Checked 42 192 48 := checked 42 192 48 (by decide +kernel)
private theorem part42_240 : Checked 42 240 48 := checked 42 240 48 (by decide +kernel)
private theorem part42_288 : Checked 42 288 48 := checked 42 288 48 (by decide +kernel)
private theorem part42_336 : Checked 42 336 48 := checked 42 336 48 (by decide +kernel)
private theorem part42_384 : Checked 42 384 17 := checked 42 384 17 (by decide +kernel)

private theorem line42 : Region 42 1 :=
  singleton 42 (merge 42 0 192 209 (merge 42 0 96 96 (merge 42 0 48 48 part42_0 part42_48) (merge 42 96 48 48 part42_96 part42_144)) (merge 42 192 96 113 (merge 42 192 48 48 part42_192 part42_240) (merge 42 288 48 65 part42_288 (merge 42 336 48 17 part42_336 part42_384))))

private theorem part43_0 : Checked 43 0 48 := checked 43 0 48 (by decide +kernel)
private theorem part43_48 : Checked 43 48 48 := checked 43 48 48 (by decide +kernel)
private theorem part43_96 : Checked 43 96 48 := checked 43 96 48 (by decide +kernel)
private theorem part43_144 : Checked 43 144 48 := checked 43 144 48 (by decide +kernel)
private theorem part43_192 : Checked 43 192 48 := checked 43 192 48 (by decide +kernel)
private theorem part43_240 : Checked 43 240 48 := checked 43 240 48 (by decide +kernel)
private theorem part43_288 : Checked 43 288 48 := checked 43 288 48 (by decide +kernel)
private theorem part43_336 : Checked 43 336 48 := checked 43 336 48 (by decide +kernel)
private theorem part43_384 : Checked 43 384 17 := checked 43 384 17 (by decide +kernel)

private theorem line43 : Region 43 1 :=
  singleton 43 (merge 43 0 192 209 (merge 43 0 96 96 (merge 43 0 48 48 part43_0 part43_48) (merge 43 96 48 48 part43_96 part43_144)) (merge 43 192 96 113 (merge 43 192 48 48 part43_192 part43_240) (merge 43 288 48 65 part43_288 (merge 43 336 48 17 part43_336 part43_384))))

private theorem part44_0 : Checked 44 0 48 := checked 44 0 48 (by decide +kernel)
private theorem part44_48 : Checked 44 48 48 := checked 44 48 48 (by decide +kernel)
private theorem part44_96 : Checked 44 96 48 := checked 44 96 48 (by decide +kernel)
private theorem part44_144 : Checked 44 144 48 := checked 44 144 48 (by decide +kernel)
private theorem part44_192 : Checked 44 192 48 := checked 44 192 48 (by decide +kernel)
private theorem part44_240 : Checked 44 240 48 := checked 44 240 48 (by decide +kernel)
private theorem part44_288 : Checked 44 288 48 := checked 44 288 48 (by decide +kernel)
private theorem part44_336 : Checked 44 336 48 := checked 44 336 48 (by decide +kernel)
private theorem part44_384 : Checked 44 384 17 := checked 44 384 17 (by decide +kernel)

private theorem line44 : Region 44 1 :=
  singleton 44 (merge 44 0 192 209 (merge 44 0 96 96 (merge 44 0 48 48 part44_0 part44_48) (merge 44 96 48 48 part44_96 part44_144)) (merge 44 192 96 113 (merge 44 192 48 48 part44_192 part44_240) (merge 44 288 48 65 part44_288 (merge 44 336 48 17 part44_336 part44_384))))

private theorem part45_0 : Checked 45 0 48 := checked 45 0 48 (by decide +kernel)
private theorem part45_48 : Checked 45 48 48 := checked 45 48 48 (by decide +kernel)
private theorem part45_96 : Checked 45 96 48 := checked 45 96 48 (by decide +kernel)
private theorem part45_144 : Checked 45 144 48 := checked 45 144 48 (by decide +kernel)
private theorem part45_192 : Checked 45 192 48 := checked 45 192 48 (by decide +kernel)
private theorem part45_240 : Checked 45 240 48 := checked 45 240 48 (by decide +kernel)
private theorem part45_288 : Checked 45 288 48 := checked 45 288 48 (by decide +kernel)
private theorem part45_336 : Checked 45 336 48 := checked 45 336 48 (by decide +kernel)
private theorem part45_384 : Checked 45 384 17 := checked 45 384 17 (by decide +kernel)

private theorem line45 : Region 45 1 :=
  singleton 45 (merge 45 0 192 209 (merge 45 0 96 96 (merge 45 0 48 48 part45_0 part45_48) (merge 45 96 48 48 part45_96 part45_144)) (merge 45 192 96 113 (merge 45 192 48 48 part45_192 part45_240) (merge 45 288 48 65 part45_288 (merge 45 336 48 17 part45_336 part45_384))))

private theorem part46_0 : Checked 46 0 48 := checked 46 0 48 (by decide +kernel)
private theorem part46_48 : Checked 46 48 48 := checked 46 48 48 (by decide +kernel)
private theorem part46_96 : Checked 46 96 48 := checked 46 96 48 (by decide +kernel)
private theorem part46_144 : Checked 46 144 48 := checked 46 144 48 (by decide +kernel)
private theorem part46_192 : Checked 46 192 48 := checked 46 192 48 (by decide +kernel)
private theorem part46_240 : Checked 46 240 48 := checked 46 240 48 (by decide +kernel)
private theorem part46_288 : Checked 46 288 48 := checked 46 288 48 (by decide +kernel)
private theorem part46_336 : Checked 46 336 48 := checked 46 336 48 (by decide +kernel)
private theorem part46_384 : Checked 46 384 17 := checked 46 384 17 (by decide +kernel)

private theorem line46 : Region 46 1 :=
  singleton 46 (merge 46 0 192 209 (merge 46 0 96 96 (merge 46 0 48 48 part46_0 part46_48) (merge 46 96 48 48 part46_96 part46_144)) (merge 46 192 96 113 (merge 46 192 48 48 part46_192 part46_240) (merge 46 288 48 65 part46_288 (merge 46 336 48 17 part46_336 part46_384))))

private theorem part47_0 : Checked 47 0 48 := checked 47 0 48 (by decide +kernel)
private theorem part47_48 : Checked 47 48 48 := checked 47 48 48 (by decide +kernel)
private theorem part47_96 : Checked 47 96 48 := checked 47 96 48 (by decide +kernel)
private theorem part47_144 : Checked 47 144 48 := checked 47 144 48 (by decide +kernel)
private theorem part47_192 : Checked 47 192 48 := checked 47 192 48 (by decide +kernel)
private theorem part47_240 : Checked 47 240 48 := checked 47 240 48 (by decide +kernel)
private theorem part47_288 : Checked 47 288 48 := checked 47 288 48 (by decide +kernel)
private theorem part47_336 : Checked 47 336 48 := checked 47 336 48 (by decide +kernel)
private theorem part47_384 : Checked 47 384 17 := checked 47 384 17 (by decide +kernel)

private theorem line47 : Region 47 1 :=
  singleton 47 (merge 47 0 192 209 (merge 47 0 96 96 (merge 47 0 48 48 part47_0 part47_48) (merge 47 96 48 48 part47_96 part47_144)) (merge 47 192 96 113 (merge 47 192 48 48 part47_192 part47_240) (merge 47 288 48 65 part47_288 (merge 47 336 48 17 part47_336 part47_384))))

private theorem part48_0 : Checked 48 0 48 := checked 48 0 48 (by decide +kernel)
private theorem part48_48 : Checked 48 48 48 := checked 48 48 48 (by decide +kernel)
private theorem part48_96 : Checked 48 96 48 := checked 48 96 48 (by decide +kernel)
private theorem part48_144 : Checked 48 144 48 := checked 48 144 48 (by decide +kernel)
private theorem part48_192 : Checked 48 192 48 := checked 48 192 48 (by decide +kernel)
private theorem part48_240 : Checked 48 240 48 := checked 48 240 48 (by decide +kernel)
private theorem part48_288 : Checked 48 288 48 := checked 48 288 48 (by decide +kernel)
private theorem part48_336 : Checked 48 336 48 := checked 48 336 48 (by decide +kernel)
private theorem part48_384 : Checked 48 384 17 := checked 48 384 17 (by decide +kernel)

private theorem line48 : Region 48 1 :=
  singleton 48 (merge 48 0 192 209 (merge 48 0 96 96 (merge 48 0 48 48 part48_0 part48_48) (merge 48 96 48 48 part48_96 part48_144)) (merge 48 192 96 113 (merge 48 192 48 48 part48_192 part48_240) (merge 48 288 48 65 part48_288 (merge 48 336 48 17 part48_336 part48_384))))

private theorem part49_0 : Checked 49 0 48 := checked 49 0 48 (by decide +kernel)
private theorem part49_48 : Checked 49 48 48 := checked 49 48 48 (by decide +kernel)
private theorem part49_96 : Checked 49 96 48 := checked 49 96 48 (by decide +kernel)
private theorem part49_144 : Checked 49 144 48 := checked 49 144 48 (by decide +kernel)
private theorem part49_192 : Checked 49 192 48 := checked 49 192 48 (by decide +kernel)
private theorem part49_240 : Checked 49 240 48 := checked 49 240 48 (by decide +kernel)
private theorem part49_288 : Checked 49 288 48 := checked 49 288 48 (by decide +kernel)
private theorem part49_336 : Checked 49 336 48 := checked 49 336 48 (by decide +kernel)
private theorem part49_384 : Checked 49 384 17 := checked 49 384 17 (by decide +kernel)

private theorem line49 : Region 49 1 :=
  singleton 49 (merge 49 0 192 209 (merge 49 0 96 96 (merge 49 0 48 48 part49_0 part49_48) (merge 49 96 48 48 part49_96 part49_144)) (merge 49 192 96 113 (merge 49 192 48 48 part49_192 part49_240) (merge 49 288 48 65 part49_288 (merge 49 336 48 17 part49_336 part49_384))))

theorem Block00 : Region 0 50 :=
  (combine 0 25 25 (combine 0 12 13 (combine 0 6 6 (combine 0 3 3 (combine 0 1 2 line0 (combine 1 1 1 line1 line2)) (combine 3 1 2 line3 (combine 4 1 1 line4 line5))) (combine 6 3 3 (combine 6 1 2 line6 (combine 7 1 1 line7 line8)) (combine 9 1 2 line9 (combine 10 1 1 line10 line11)))) (combine 12 6 7 (combine 12 3 3 (combine 12 1 2 line12 (combine 13 1 1 line13 line14)) (combine 15 1 2 line15 (combine 16 1 1 line16 line17))) (combine 18 3 4 (combine 18 1 2 line18 (combine 19 1 1 line19 line20)) (combine 21 2 2 (combine 21 1 1 line21 line22) (combine 23 1 1 line23 line24))))) (combine 25 12 13 (combine 25 6 6 (combine 25 3 3 (combine 25 1 2 line25 (combine 26 1 1 line26 line27)) (combine 28 1 2 line28 (combine 29 1 1 line29 line30))) (combine 31 3 3 (combine 31 1 2 line31 (combine 32 1 1 line32 line33)) (combine 34 1 2 line34 (combine 35 1 1 line35 line36)))) (combine 37 6 7 (combine 37 3 3 (combine 37 1 2 line37 (combine 38 1 1 line38 line39)) (combine 40 1 2 line40 (combine 41 1 1 line41 line42))) (combine 43 3 4 (combine 43 1 2 line43 (combine 44 1 1 line44 line45)) (combine 46 2 2 (combine 46 1 1 line46 line47) (combine 48 1 1 line48 line49))))))

end XorOpenProblems.PriceTable
