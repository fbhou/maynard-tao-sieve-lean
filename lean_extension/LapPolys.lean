module

public import LapLimit

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The two integer polynomials for the ten-term trial. -/
def table : Pencil (Fin 10) where
  key := ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(1,1),(2,1),(3,1)]
  v := ![1831276,6586105,-6409336,3091730,-829225,89415,-31106,-519138,-79467,55301]
  order := by intro i;fin_cases i <;> decide

def gramPoly (z : ℝ) :=
    (3353571788176)*(1/z)^1 +
    (24008024697448)*(1/z)^2 +
    (37494368269906)*(1/z)^3 +
    (-452035773692936)*(1/z)^4 +
    (1924740314686860)*(1/z)^5 +
    (-6059554386362832)*(1/z)^6 +
    (15341967199132632)*(1/z)^7 +
    (-31348507552736256)*(1/z)^8 +
    (49483520035346160)*(1/z)^9 +
    (-53408438958468960)*(1/z)^10 +
    (29012409226080000)*(1/z)^11

def sumPoly (z : ℝ) :=
    (20768380251784)*(1/z)^2 +
    (-34111102436210)*(1/z)^3 +
    (-595348777401922)*(1/z)^4 +
    (4126680026820338)*(1/z)^5 +
    (-17275869848450076)*(1/z)^6 +
    (55989774813133308)*(1/z)^7 +
    (-147658460515263576)*(1/z)^8 +
    (315192506549904504)*(1/z)^9 +
    (-516387036034125312)*(1/z)^10 +
    (573341585498380800)*(1/z)^11 +
    (-319136501486880000)*(1/z)^12

def polyRow (z c : ℝ) (i : Fin 10) :=
  ∑ j : Fin 10, table.v i*table.v j*entry z c (moment z) (table.key i) (table.key j)

set_option maxHeartbeats 2500000 in
lemma eval0 (z c : ℝ) :
    polyRow z c 0 =
    c*((3353571788176)*(1/z)^1 +
    (12004012348724)*(1/z)^2 +
    (-24425211345560)*(1/z)^3 +
    (33679813665096)*(1/z)^4 +
    (-35837327821944)*(1/z)^5 +
    (19649225224800)*(1/z)^6)+((20768380251784)*(1/z)^2 +
    (-96332973774040)*(1/z)^3 +
    (196962318821888)*(1/z)^4 +
    (-284345268100712)*(1/z)^5 +
    (268918100969640)*(1/z)^6 +
    (-117895351348800)*(1/z)^7) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval1 (z c : ℝ) :
    polyRow z c 1 =
    c*((12060976019980)*(1/z)^2 +
    (86548690759920)*(1/z)^3 +
    (-260113554012660)*(1/z)^4 +
    (485558733843390)*(1/z)^5 +
    (-646622313612480)*(1/z)^6 +
    (424005536574000)*(1/z)^7)+((62631606102090)*(1/z)^3 +
    (-688609865797540)*(1/z)^4 +
    (2094068273396090)*(1/z)^5 +
    (-4090954102137990)*(1/z)^6 +
    (5109349937739480)*(1/z)^7 +
    (-2968038756018000)*(1/z)^8) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval2 (z c : ℝ) :
    polyRow z c 2 =
    c*((-23474526385472)*(1/z)^3 +
    (-252876621646448)*(1/z)^4 +
    (1005874090295712)*(1/z)^5 +
    (-2365688430059712)*(1/z)^6 +
    (3784109661295680)*(1/z)^7 +
    (-2888377523337600)*(1/z)^8)+((-98426660348704)*(1/z)^4 +
    (2175044268980352)*(1/z)^5 +
    (-8740505233329664)*(1/z)^6 +
    (21398116644425504)*(1/z)^7 +
    (-32801935644364800)*(1/z)^8 +
    (23107020186700800)*(1/z)^9) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval3 (z c : ℝ) :
    polyRow z c 3 =
    c*((33970865684880)*(1/z)^4 +
    (488121973759320)*(1/z)^5 +
    (-2416433195643360)*(1/z)^6 +
    (6852849101938800)*(1/z)^7 +
    (-12798146090894400)*(1/z)^8 +
    (11146344570144000)*(1/z)^9)+((108466038200280)*(1/z)^5 +
    (-4599991413399720)*(1/z)^6 +
    (22960274019901080)*(1/z)^7 +
    (-67446109217661360)*(1/z)^8 +
    (122103583050052800)*(1/z)^9 +
    (-100317101131296000)*(1/z)^10) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval4 (z c : ℝ) :
    polyRow z c 4 =
    c*((-36444956186400)*(1/z)^5 +
    (-654744497286600)*(1/z)^6 +
    (3878300649078000)*(1/z)^7 +
    (-12873803502006000)*(1/z)^8 +
    (27493481399706000)*(1/z)^9 +
    (-26905793256720000)*(1/z)^10)+((-79920639162000)*(1/z)^6 +
    (6755334838054800)*(1/z)^7 +
    (-40280679103670400)*(1/z)^8 +
    (137938744910048400)*(1/z)^9 +
    (-287565130636542000)*(1/z)^10 +
    (269057932567200000)*(1/z)^11) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval5 (z c : ℝ) :
    polyRow z c 5 =
    c*((19649225224800)*(1/z)^6 +
    (423671775415200)*(1/z)^7 +
    (-2921799004812000)*(1/z)^8 +
    (11110532639446800)*(1/z)^9 +
    (-26706421383667200)*(1/z)^10 +
    (29012409226080000)*(1/z)^11)+((23439827509200)*(1/z)^7 +
    (-4764886150464000)*(1/z)^8 +
    (33038926957832400)*(1/z)^9 +
    (-129183010839939600)*(1/z)^10 +
    (304527062892888000)*(1/z)^11 +
    (-319136501486880000)*(1/z)^12) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval6 (z c : ℝ) :
    polyRow z c 6 =
    c*((-56963671256)*(1/z)^2 +
    (-203899798894)*(1/z)^3 +
    (416821084332)*(1/z)^4 +
    (-539787706020)*(1/z)^5 +
    (618619392972)*(1/z)^6 +
    (-354403473672)*(1/z)^7)+((-409734764260)*(1/z)^3 +
    (612939717326)*(1/z)^4 +
    (1178111692388)*(1/z)^5 +
    (-6211092416360)*(1/z)^6 +
    (13053584499064)*(1/z)^7 +
    (-11537144353896)*(1/z)^8) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval7 (z c : ℝ) :
    polyRow z c 7 =
    c*((-950684960088)*(1/z)^3 +
    (-6822046448352)*(1/z)^4 +
    (20535284373552)*(1/z)^5 +
    (-37195285600908)*(1/z)^6 +
    (51463904626440)*(1/z)^7 +
    (-34799506300224)*(1/z)^8)+((-5887509794892)*(1/z)^4 +
    (33780010636512)*(1/z)^5 +
    (-49398427916532)*(1/z)^6 +
    (-28465653073968)*(1/z)^7 +
    (256164636278088)*(1/z)^8 +
    (-345471603787008)*(1/z)^9) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval8 (z c : ℝ) :
    polyRow z c 8 =
    c*((-291052019784)*(1/z)^4 +
    (-3135324235206)*(1/z)^5 +
    (12481350532572)*(1/z)^6 +
    (-28836248777712)*(1/z)^7 +
    (47220904262232)*(1/z)^8 +
    (-36866635793280)*(1/z)^9)+((-1511407984572)*(1/z)^5 +
    (19645225724658)*(1/z)^6 +
    (-58626292594092)*(1/z)^7 +
    (85904729427252)*(1/z)^8 +
    (-18564446711208)*(1/z)^9 +
    (-97943446226880)*(1/z)^10) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2500000 in
lemma eval9 (z c : ℝ) :
    polyRow z c 9 =
    c*((607628364456)*(1/z)^5 +
    (8730915465084)*(1/z)^6 +
    (-43242777544104)*(1/z)^7 +
    (121197170351736)*(1/z)^8 +
    (-229971938157360)*(1/z)^9 +
    (203775681918240)*(1/z)^10)+((2547733217892)*(1/z)^6 +
    (-64806741978960)*(1/z)^7 +
    (272656135563540)*(1/z)^8 +
    (-631732504231680)*(1/z)^9 +
    (776150019879168)*(1/z)^10 +
    (-243409961707200)*(1/z)^11) := by
  norm_num [polyRow,Fin.sum_univ_succ,table,entry,gramEntry,radiusEntry,edgeEntry,
    L,drag,moment,Finset.sum_range_succ,Nat.choose,Nat.factorial,Matrix.cons_val_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem formula (z c : ℝ) :
    table.form (entry z c (moment z)) = c*gramPoly z+sumPoly z := by
  change (∑ i : Fin 10,polyRow z c i) = _
  rw [show (∑ i : Fin 10,polyRow z c i) =
      polyRow z c 0+polyRow z c 1+polyRow z c 2+polyRow z c 3+polyRow z c 4+polyRow z c 5+polyRow z c 6+polyRow z c 7+polyRow z c 8+polyRow z c 9 by
    norm_num [Fin.sum_univ_succ];ring]
  rw [eval0,eval1,eval2,eval3,eval4,eval5,eval6,eval7,eval8,eval9]
  unfold gramPoly sumPoly
  ring

end
end XorOpenProblems.Laplace
