module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import ENReplay.Keys.P000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (143707) 8388608, degreeTerms% "03854 1;03857 -1;15984 -1;16010 -1;16158 -1;16171 -1;16354 -1;16384 -1;16624 -1;16656 -1;16365 -2;16390 -2;16629 -2;16661 -2;17179 -2;17218 -2;17399 -2;17433 -2;17186 -1;17225 -1;17406 -1;17440 -1;17579 -1;17610 -1;17630 -1;17647 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03857 P004.1446;15984 P004.1414;16010 P004.1383;16158 P004.1415;16171 P004.1385;16354 P004.1416;16384 P004.1387;16624 P004.1417;16656 P004.1389;16365 P004.1418;16390 P004.1391;16629 P004.1419;16661 P004.1393;17179 P004.1420;17218 P004.1395;17399 P004.1421;17433 P004.1397;16365 P004.1422;16390 P004.1399;16629 P004.1423;16661 P004.1401;17179 P004.1424;17218 P004.1403;17399 P004.1425;17433 P004.1405;17186 P004.1426;17225 P004.1407;17406 P004.1427;17440 P004.1409;17579 P004.1428;17610 P004.1411;17630 P004.1429;17647 P004.1413"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-697983) 33554432, degreeTerms% "03854 1;03856 -1;16186 -1;16203 -1;16354 -2;16384 -2;16624 -1;16656 -1;16821 -2;16846 -2;17179 -4;17218 -4;17399 -2;17433 -2;17488 -1;17507 -1;17579 -2;17610 -2;17630 -1;17647 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03856 P001.0538;16186 P004.1439;16203 P004.1447;16354 P004.1416;16384 P004.1387;16354 P004.1431;16384 P004.1443;16624 P004.1417;16656 P004.1389;16821 P004.1440;16846 P004.1394;17179 P004.1420;17218 P004.1395;17179 P004.1433;17218 P004.1396;17399 P004.1421;17433 P004.1397;16821 P004.1441;16846 P004.1402;17179 P004.1424;17218 P004.1403;17179 P004.1435;17218 P004.1404;17399 P004.1425;17433 P004.1405;17488 P004.1442;17507 P004.1410;17579 P004.1428;17610 P004.1411;17579 P004.1437;17610 P004.1412;17630 P004.1429;17647 P004.1413"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (36847) 16777216, degreeTerms% "03854 1;03855 -1;16196 -1;16209 -1;16365 -2;16390 -2;16629 -1;16661 -1;16821 -1;16846 -1;17179 -2;17218 -2;17399 -1;17433 -1;16827 -1;16852 -1;17186 -2;17225 -2;17406 -1;17440 -1;17488 -1;17507 -1;17579 -2;17610 -2;17630 -1;17647 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03855 P004.1448;16196 P004.1449;16209 P004.1451;16365 P004.1418;16390 P004.1391;16365 P004.1432;16390 P004.1444;16629 P004.1419;16661 P004.1393;16821 P004.1440;16846 P004.1394;17179 P004.1420;17218 P004.1395;17179 P004.1433;17218 P004.1396;17399 P004.1421;17433 P004.1397;16827 P004.1450;16852 P004.1406;17186 P004.1426;17225 P004.1407;17186 P004.1436;17225 P004.1408;17406 P004.1427;17440 P004.1409;17488 P004.1442;17507 P004.1410;17579 P004.1428;17610 P004.1411;17579 P004.1437;17610 P004.1412;17630 P004.1429;17647 P004.1413"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (36847) 16777216, degreeTerms% "03854 1;03855 -1;16196 -1;16209 -1;16365 -2;16390 -2;16629 -1;16661 -1;16821 -1;16846 -1;17179 -2;17218 -2;17399 -1;17433 -1;16827 -1;16852 -1;17186 -2;17225 -2;17406 -1;17440 -1;17488 -1;17507 -1;17579 -2;17610 -2;17630 -1;17647 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00965 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-590693) 67108864, degreeTerms% "00965 1;00968 -1;03863 -1;04190 -2;04677 -1;04873 -2;05758 -4;06921 -2;07366 -1;07993 -2;08207 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00968 P001.0523;03863 P001.0538;04190 P001.0539;04190 P001.0540;04677 P001.0541;04873 P001.0578;05758 P001.0543;05758 P001.0574;06921 P001.0545;04873 P001.0601;05758 P001.0547;05758 P001.0575;06921 P001.0549;07366 P001.0550;07993 P001.0551;07993 P001.0552;08207 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00965 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7667) 8388608, degreeTerms% "00965 1;00967 -1;04035 -1;04190 -1;04606 -1;04677 -1;05559 -2;05758 -2;06721 -2;06921 -2;07793 -1;07993 -1;08117 -1;08207 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00967 P001.0576;04035 P001.0554;04190 P001.0539;04606 P001.0555;04677 P001.0541;05559 P001.0556;05758 P001.0543;06721 P001.0557;06921 P001.0545;05559 P001.0558;05758 P001.0547;06721 P001.0559;06921 P001.0549;07793 P001.0560;07993 P001.0551;08117 P001.0561;08207 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (7667) 8388608, degreeTerms% "00965 1;00967 -1;04035 -1;04190 -1;04606 -1;04677 -1;05559 -2;05758 -2;06721 -2;06921 -2;07793 -1;07993 -1;08117 -1;08207 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00965 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-69241) 33554432, degreeTerms% "00965 1;00966 -1;04769 -1;04873 -1;05559 -2;05758 -2;06721 -1;06921 -1;07256 -1;07366 -1;07793 -2;07993 -2;08117 -1;08207 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00966 P001.0566;04769 P001.0567;04873 P001.0578;05559 P001.0556;05758 P001.0543;05559 P001.0563;05758 P001.0574;06721 P001.0557;06921 P001.0545;07256 P001.0568;07366 P001.0550;07793 P001.0560;07993 P001.0551;07793 P001.0565;07993 P001.0552;08117 P001.0561;08207 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-69241) 33554432, degreeTerms% "00965 1;00966 -1;04769 -1;04873 -1;05559 -2;05758 -2;06721 -1;06921 -1;07256 -1;07366 -1;07793 -2;07993 -2;08117 -1;08207 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-974387) 33554432, degreeTerms% "03859 1;03863 -1;15953 -1;16011 -2;16172 -1;16206 -2;16386 -4;16657 -2;16847 -1;17219 -2;17434 -1;16210 -1;16391 -2;16662 -1;16848 -2;17220 -4;17435 -2;17508 -1;17611 -2;17648 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03863 P001.0538;15953 P004.1382;16011 P004.1383;16011 P004.1384;16172 P004.1385;16206 P004.1447;16386 P004.1387;16386 P004.1443;16657 P004.1389;16206 P004.1451;16386 P004.1391;16386 P004.1444;16657 P004.1393;16847 P004.1394;17219 P004.1395;17219 P004.1396;17434 P004.1397;16210 P004.1452;16391 P004.1399;16391 P004.1445;16662 P004.1401;16848 P004.1402;17220 P004.1403;17220 P004.1404;17435 P004.1405;16848 P004.1406;17220 P004.1407;17220 P004.1408;17435 P004.1409;17508 P004.1410;17611 P004.1411;17611 P004.1412;17648 P004.1413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (829371) 67108864, degreeTerms% "03859 1;03862 -1;15985 -1;16011 -1;16159 -1;16172 -1;16356 -2;16386 -2;16625 -2;16657 -2;17180 -1;17219 -1;17400 -1;17434 -1;16366 -1;16391 -1;16630 -1;16662 -1;17181 -2;17220 -2;17401 -2;17435 -2;17580 -1;17611 -1;17631 -1;17648 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03862 P004.1446;15985 P004.1414;16011 P004.1383;16159 P004.1415;16172 P004.1385;16356 P004.1416;16386 P004.1387;16625 P004.1417;16657 P004.1389;16356 P004.1418;16386 P004.1391;16625 P004.1419;16657 P004.1393;17180 P004.1420;17219 P004.1395;17400 P004.1421;17434 P004.1397;16366 P004.1422;16391 P004.1399;16630 P004.1423;16662 P004.1401;17181 P004.1424;17220 P004.1403;17401 P004.1425;17435 P004.1405;17181 P004.1426;17220 P004.1407;17401 P004.1427;17435 P004.1409;17580 P004.1428;17611 P004.1411;17631 P004.1429;17648 P004.1413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (829371) 67108864, degreeTerms% "03859 1;03862 -1;15985 -1;16011 -1;16159 -1;16172 -1;16356 -2;16386 -2;16625 -2;16657 -2;17180 -1;17219 -1;17400 -1;17434 -1;16366 -1;16391 -1;16630 -1;16662 -1;17181 -2;17220 -2;17401 -2;17435 -2;17580 -1;17611 -1;17631 -1;17648 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (551735) 33554432, degreeTerms% "03859 1;03861 -1;16188 -1;16206 -1;16356 -2;16386 -2;16625 -1;16657 -1;16822 -1;16847 -1;17180 -2;17219 -2;17400 -1;17434 -1;16823 -1;16848 -1;17181 -2;17220 -2;17401 -1;17435 -1;17489 -1;17508 -1;17580 -2;17611 -2;17631 -1;17648 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03861 P004.1453;16188 P004.1439;16206 P004.1447;16356 P004.1416;16386 P004.1387;16356 P004.1431;16386 P004.1443;16625 P004.1417;16657 P004.1389;16822 P004.1440;16847 P004.1394;17180 P004.1420;17219 P004.1395;17180 P004.1433;17219 P004.1396;17400 P004.1421;17434 P004.1397;16823 P004.1441;16848 P004.1402;17181 P004.1424;17220 P004.1403;17181 P004.1435;17220 P004.1404;17401 P004.1425;17435 P004.1405;17489 P004.1442;17508 P004.1410;17580 P004.1428;17611 P004.1411;17580 P004.1437;17611 P004.1412;17631 P004.1429;17648 P004.1413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (551735) 33554432, degreeTerms% "03859 1;03861 -1;16188 -1;16206 -1;16356 -2;16386 -2;16625 -1;16657 -1;16822 -1;16847 -1;17180 -2;17219 -2;17400 -1;17434 -1;16823 -1;16848 -1;17181 -2;17220 -2;17401 -1;17435 -1;17489 -1;17508 -1;17580 -2;17611 -2;17631 -1;17648 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1617741) 67108864, degreeTerms% "03859 1;03860 -1;16197 -1;16210 -1;16366 -2;16391 -2;16630 -1;16662 -1;16823 -2;16848 -2;17181 -4;17220 -4;17401 -2;17435 -2;17489 -1;17508 -1;17580 -2;17611 -2;17631 -1;17648 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03860 P001.0538;16197 P004.1454;16210 P004.1452;16366 P004.1422;16391 P004.1399;16366 P004.1434;16391 P004.1445;16630 P004.1423;16662 P004.1401;16823 P004.1441;16848 P004.1402;17181 P004.1424;17220 P004.1403;17181 P004.1435;17220 P004.1404;17401 P004.1425;17435 P004.1405;16823 P004.1450;16848 P004.1406;17181 P004.1426;17220 P004.1407;17181 P004.1436;17220 P004.1408;17401 P004.1427;17435 P004.1409;17489 P004.1442;17508 P004.1410;17580 P004.1428;17611 P004.1411;17580 P004.1437;17611 P004.1412;17631 P004.1429;17648 P004.1413"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.DegreeTransfer.Extensions.x4_63_5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00442 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4386139) 67108864, degreeTerms% "00442 1;00445 -1;00984 -1;01656 -2;02387 -1;02492 -1;02999 -2;03507 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00445 P001.0481;00984 P001.0523;01656 P001.0524;01656 P001.0525;02387 P001.0526;02492 P001.0577;02999 P001.0528;02999 P001.0570;03507 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00442 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1325433) 67108864, degreeTerms% "00442 1;00444 -1;01231 -1;01656 -1;02180 -1;02387 -1;02695 -1;02999 -1;03261 -1;03507 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00444 P001.0571;01231 P001.0531;01656 P001.0524;02180 P001.0532;02387 P001.0526;02695 P001.0573;02999 P001.0528;03261 P001.0534;03507 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (1325433) 67108864, degreeTerms% "00442 1;00444 -1;01231 -1;01656 -1;02180 -1;02387 -1;02695 -1;02999 -1;03261 -1;03507 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00442 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (230937) 16777216, degreeTerms% "00442 1;00443 -1;01895 -1;02492 -1;02695 -2;02999 -2;03261 -1;03507 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00443 P001.0481;01895 P001.0537;02492 P001.0577;02695 P001.0573;02999 P001.0528;02695 P001.0536;02999 P001.0570;03261 P001.0534;03507 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1242555) 67108864, degreeTerms% "00980 1;00984 -1;03868 -1;04197 -2;04683 -1;04885 -1;05772 -2;06940 -1;04894 -1;05796 -2;06965 -1;07384 -1;08021 -2;08222 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00984 P001.0523;03868 P001.0538;04197 P001.0539;04197 P001.0540;04683 P001.0541;04885 P001.0578;05772 P001.0543;05772 P001.0574;06940 P001.0545;04894 P001.0546;05796 P001.0547;05796 P001.0575;06965 P001.0549;07384 P001.0550;08021 P001.0551;08021 P001.0552;08222 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (63651) 33554432, degreeTerms% "00980 1;00983 -1;04042 -1;04197 -1;04612 -1;04683 -1;05573 -1;05772 -1;06740 -1;06940 -1;05636 -1;05796 -1;06765 -1;06965 -1;07821 -1;08021 -1;08132 -1;08222 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00983 P001.0576;04042 P001.0554;04197 P001.0539;04612 P001.0555;04683 P001.0541;05573 P001.0556;05772 P001.0543;06740 P001.0557;06940 P001.0545;05636 P001.0558;05796 P001.0547;06765 P001.0559;06965 P001.0549;07821 P001.0560;08021 P001.0551;08132 P001.0561;08222 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (63651) 33554432, degreeTerms% "00980 1;00983 -1;04042 -1;04197 -1;04612 -1;04683 -1;05573 -1;05772 -1;06740 -1;06940 -1;05636 -1;05796 -1;06765 -1;06965 -1;07821 -1;08021 -1;08132 -1;08222 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1384875) 67108864, degreeTerms% "00980 1;00982 -1;04781 -1;04885 -1;05573 -2;05772 -2;06740 -1;06940 -1;07274 -1;07384 -1;07821 -2;08021 -2;08132 -1;08222 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00982 P001.0523;04781 P001.0567;04885 P001.0578;05573 P001.0556;05772 P001.0543;05573 P001.0563;05772 P001.0574;06740 P001.0557;06940 P001.0545;07274 P001.0568;07384 P001.0550;07821 P001.0560;08021 P001.0551;07821 P001.0565;08021 P001.0552;08132 P001.0561;08222 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-164203) 33554432, degreeTerms% "00980 1;00981 -1;04833 -1;04894 -1;05636 -2;05796 -2;06765 -1;06965 -1;07274 -1;07384 -1;07821 -2;08021 -2;08132 -1;08222 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00981 P001.0523;04833 P001.0579;04894 P001.0546;05636 P001.0558;05796 P001.0547;05636 P001.0564;05796 P001.0575;06765 P001.0559;06965 P001.0549;07274 P001.0568;07384 P001.0550;07821 P001.0560;08021 P001.0551;07821 P001.0565;08021 P001.0552;08132 P001.0561;08222 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-533449) 67108864, degreeTerms% "03864 1;03868 -1;15954 -1;16012 -2;16173 -1;16208 -1;16388 -2;16660 -1;16211 -2;16393 -4;16665 -2;16851 -2;17224 -4;17439 -2;16854 -1;17228 -2;17443 -1;17511 -1;17615 -2;17651 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03868 P001.0538;15954 P004.1382;16012 P004.1383;16012 P004.1384;16173 P004.1385;16208 P004.1447;16388 P004.1387;16388 P004.1443;16660 P004.1389;16211 P004.1390;16393 P004.1391;16393 P004.1444;16665 P004.1393;16851 P004.1394;17224 P004.1395;17224 P004.1396;17439 P004.1397;16211 P004.1398;16393 P004.1399;16393 P004.1445;16665 P004.1401;16851 P004.1402;17224 P004.1403;17224 P004.1404;17439 P004.1405;16854 P004.1406;17228 P004.1407;17228 P004.1408;17443 P004.1409;17511 P004.1410;17615 P004.1411;17615 P004.1412;17651 P004.1413"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (11681) 67108864, degreeTerms% "03864 1;03867 -1;15986 -1;16012 -1;16160 -1;16173 -1;16358 -1;16388 -1;16628 -1;16660 -1;16368 -2;16393 -2;16633 -2;16665 -2;17185 -2;17224 -2;17405 -2;17439 -2;17189 -1;17228 -1;17409 -1;17443 -1;17584 -1;17615 -1;17634 -1;17651 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03867 P004.1446;15986 P004.1414;16012 P004.1383;16160 P004.1415;16173 P004.1385;16358 P004.1416;16388 P004.1387;16628 P004.1417;16660 P004.1389;16368 P004.1418;16393 P004.1391;16633 P004.1419;16665 P004.1393;17185 P004.1420;17224 P004.1395;17405 P004.1421;17439 P004.1397;16368 P004.1422;16393 P004.1399;16633 P004.1423;16665 P004.1401;17185 P004.1424;17224 P004.1403;17405 P004.1425;17439 P004.1405;17189 P004.1426;17228 P004.1407;17409 P004.1427;17443 P004.1409;17584 P004.1428;17615 P004.1411;17634 P004.1429;17651 P004.1413"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (11681) 67108864, degreeTerms% "03864 1;03867 -1;15986 -1;16012 -1;16160 -1;16173 -1;16358 -1;16388 -1;16628 -1;16660 -1;16368 -2;16393 -2;16633 -2;16665 -2;17185 -2;17224 -2;17405 -2;17439 -2;17189 -1;17228 -1;17409 -1;17443 -1;17584 -1;17615 -1;17634 -1;17651 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (129071) 67108864, degreeTerms% "03864 1;03866 -1;16190 -1;16208 -1;16358 -2;16388 -2;16628 -1;16660 -1;16826 -2;16851 -2;17185 -4;17224 -4;17405 -2;17439 -2;17492 -1;17511 -1;17584 -2;17615 -2;17634 -1;17651 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03866 P001.0538;16190 P004.1439;16208 P004.1447;16358 P004.1416;16388 P004.1387;16358 P004.1431;16388 P004.1443;16628 P004.1417;16660 P004.1389;16826 P004.1440;16851 P004.1394;17185 P004.1420;17224 P004.1395;17185 P004.1433;17224 P004.1396;17405 P004.1421;17439 P004.1397;16826 P004.1441;16851 P004.1402;17185 P004.1424;17224 P004.1403;17185 P004.1435;17224 P004.1404;17405 P004.1425;17439 P004.1405;17492 P004.1442;17511 P004.1410;17584 P004.1428;17615 P004.1411;17584 P004.1437;17615 P004.1412;17634 P004.1429;17651 P004.1413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (81887) 16777216, degreeTerms% "03864 1;03865 -1;16199 -1;16211 -1;16368 -2;16393 -2;16633 -1;16665 -1;16826 -1;16851 -1;17185 -2;17224 -2;17405 -1;17439 -1;16829 -1;16854 -1;17189 -2;17228 -2;17409 -1;17443 -1;17492 -1;17511 -1;17584 -2;17615 -2;17634 -1;17651 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03865 P004.1448;16199 P004.1449;16211 P004.1390;16368 P004.1418;16393 P004.1391;16368 P004.1432;16393 P004.1444;16633 P004.1419;16665 P004.1393;16826 P004.1440;16851 P004.1394;17185 P004.1420;17224 P004.1395;17185 P004.1433;17224 P004.1396;17405 P004.1421;17439 P004.1397;16829 P004.1450;16854 P004.1406;17189 P004.1426;17228 P004.1407;17189 P004.1436;17228 P004.1408;17409 P004.1427;17443 P004.1409;17492 P004.1442;17511 P004.1410;17584 P004.1428;17615 P004.1411;17584 P004.1437;17615 P004.1412;17634 P004.1429;17651 P004.1413"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (81887) 16777216, degreeTerms% "03864 1;03865 -1;16199 -1;16211 -1;16368 -2;16393 -2;16633 -1;16665 -1;16826 -1;16851 -1;17185 -2;17224 -2;17405 -1;17439 -1;16829 -1;16854 -1;17189 -2;17228 -2;17409 -1;17443 -1;17492 -1;17511 -1;17584 -2;17615 -2;17634 -1;17651 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00072 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-312827) 8388608, degreeTerms% "00072 1;00073 -1;00469 -1;00594 -2;00680 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00073 P001.0443;00469 P001.0483;00594 P001.0482;00594 P001.0479;00680 P001.0602"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00072 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (136151) 67108864, degreeTerms% "00072 1;00077 -1;00278 -1;00594 -1;00527 -1;00680 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00077 P001.0603;00278 P001.0481;00527 P001.0604;00594 P001.0482;00680 P001.0602"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00072 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (136151) 67108864, degreeTerms% "00072 1;00077 -1;00278 -1;00594 -1;00527 -1;00680 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00077 P001.0603;00278 P001.0481;00527 P001.0604;00594 P001.0482;00680 P001.0602"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00466 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-75691) 16777216, degreeTerms% "00466 1;00469 -1;00996 -1;01677 -2;02403 -1;02504 -1;03075 -2;03518 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00469 P001.0481;00996 P001.0523;01677 P001.0524;01677 P001.0525;02403 P001.0526;02504 P001.0527;03075 P001.0528;03075 P001.0570;03518 P001.0605"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00466 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (63101) 33554432, degreeTerms% "00466 1;00468 -1;01176 -1;01677 -1;02217 -1;02403 -1;02731 -1;03075 -1;03272 -1;03518 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00468 P001.0571;01176 P001.0531;01677 P001.0524;02217 P001.0532;02403 P001.0526;02731 P001.0533;03075 P001.0528;03272 P001.0606;03518 P001.0605"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (63101) 33554432, degreeTerms% "00466 1;00468 -1;01176 -1;01677 -1;02217 -1;02403 -1;02731 -1;03075 -1;03272 -1;03518 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00466 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-296561) 16777216, degreeTerms% "00466 1;00467 -1;02022 -1;02504 -1;02731 -2;03075 -2;03272 -1;03518 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00467 P001.0481;02022 P001.0537;02504 P001.0527;02731 P001.0533;03075 P001.0528;02731 P001.0581;03075 P001.0570;03272 P001.0606;03518 P001.0605"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00993 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1117553) 33554432, degreeTerms% "00993 1;00996 -1;03872 -1;04203 -2;04688 -1;04899 -2;05815 -4;07010 -2;07406 -1;08066 -2;08226 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00996 P001.0523;03872 P001.0538;04203 P001.0539;04203 P001.0540;04688 P001.0541;04899 P001.0542;05815 P001.0543;05815 P001.0574;07010 P001.0545;04899 P001.0546;05815 P001.0547;05815 P001.0575;07010 P001.0549;07406 P001.0550;08066 P001.0551;08066 P001.0552;08226 P004.1455"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00993 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7447) 33554432, degreeTerms% "00993 1;00995 -1;04055 -1;04203 -1;04624 -1;04688 -1;05671 -2;05815 -2;06810 -2;07010 -2;07866 -1;08066 -1;08136 -1;08226 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00995 P001.0576;04055 P001.0554;04203 P001.0539;04624 P001.0555;04688 P001.0541;05671 P001.0556;05815 P001.0543;06810 P001.0557;07010 P001.0545;05671 P001.0558;05815 P001.0547;06810 P001.0559;07010 P001.0549;07866 P001.0560;08066 P001.0551;08136 P004.1456;08226 P004.1455"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (7447) 33554432, degreeTerms% "00993 1;00995 -1;04055 -1;04203 -1;04624 -1;04688 -1;05671 -2;05815 -2;06810 -2;07010 -2;07866 -1;08066 -1;08136 -1;08226 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00993 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-167589) 67108864, degreeTerms% "00993 1;00994 -1;04851 -1;04899 -1;05671 -2;05815 -2;06810 -1;07010 -1;07296 -1;07406 -1;07866 -2;08066 -2;08136 -1;08226 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00994 P001.0566;04851 P001.0567;04899 P001.0542;05671 P001.0556;05815 P001.0543;05671 P001.0563;05815 P001.0574;06810 P001.0557;07010 P001.0545;07296 P001.0568;07406 P001.0550;07866 P001.0560;08066 P001.0551;07866 P001.0565;08066 P001.0552;08136 P004.1456;08226 P004.1455"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-167589) 67108864, degreeTerms% "00993 1;00994 -1;04851 -1;04899 -1;05671 -2;05815 -2;06810 -1;07010 -1;07296 -1;07406 -1;07866 -2;08066 -2;08136 -1;08226 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03869 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-745275) 67108864, degreeTerms% "03869 1;03872 -1;15955 -1;16013 -2;16174 -1;16212 -3;16396 -6;16672 -3;16858 -3;17235 -6;17451 -3;17515 -1;17622 -2;17652 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03872 P001.0538;15955 P004.1382;16013 P004.1383;16013 P004.1384;16174 P004.1385;16212 P004.1386;16396 P004.1387;16396 P004.1443;16672 P004.1389;16212 P004.1390;16396 P004.1391;16396 P004.1444;16672 P004.1393;16858 P004.1394;17235 P004.1395;17235 P004.1396;17451 P004.1397;16212 P004.1398;16396 P004.1399;16396 P004.1445;16672 P004.1401;16858 P004.1402;17235 P004.1403;17235 P004.1404;17451 P004.1405;16858 P004.1406;17235 P004.1407;17235 P004.1408;17451 P004.1409;17515 P004.1410;17622 P004.1411;17622 P004.1412;17652 P004.1413"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03869 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8889) 16777216, degreeTerms% "03869 1;03871 -1;15988 -1;16013 -1;16162 -1;16174 -1;16373 -3;16396 -3;16640 -3;16672 -3;17196 -3;17235 -3;17417 -3;17451 -3;17591 -1;17622 -1;17635 -1;17652 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03871 P004.1446;15988 P004.1414;16013 P004.1383;16162 P004.1415;16174 P004.1385;16373 P004.1416;16396 P004.1387;16640 P004.1417;16672 P004.1389;16373 P004.1418;16396 P004.1391;16640 P004.1419;16672 P004.1393;17196 P004.1420;17235 P004.1395;17417 P004.1421;17451 P004.1397;16373 P004.1422;16396 P004.1399;16640 P004.1423;16672 P004.1401;17196 P004.1424;17235 P004.1403;17417 P004.1425;17451 P004.1405;17196 P004.1426;17235 P004.1407;17417 P004.1427;17451 P004.1409;17591 P004.1428;17622 P004.1411;17635 P004.1429;17652 P004.1413"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-8889) 16777216, degreeTerms% "03869 1;03871 -1;15988 -1;16013 -1;16162 -1;16174 -1;16373 -3;16396 -3;16640 -3;16672 -3;17196 -3;17235 -3;17417 -3;17451 -3;17591 -1;17622 -1;17635 -1;17652 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03869 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4669) 8388608, degreeTerms% "03869 1;03870 -1;16202 -1;16212 -1;16373 -2;16396 -2;16640 -1;16672 -1;16833 -2;16858 -2;17196 -4;17235 -4;17417 -2;17451 -2;17496 -1;17515 -1;17591 -2;17622 -2;17635 -1;17652 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03870 P004.1438;16202 P004.1439;16212 P004.1386;16373 P004.1416;16396 P004.1387;16373 P004.1431;16396 P004.1443;16640 P004.1417;16672 P004.1389;16833 P004.1440;16858 P004.1394;17196 P004.1420;17235 P004.1395;17196 P004.1433;17235 P004.1396;17417 P004.1421;17451 P004.1397;16833 P004.1441;16858 P004.1402;17196 P004.1424;17235 P004.1403;17196 P004.1435;17235 P004.1404;17417 P004.1425;17451 P004.1405;17496 P004.1442;17515 P004.1410;17591 P004.1428;17622 P004.1411;17591 P004.1437;17622 P004.1412;17635 P004.1429;17652 P004.1413"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-4669) 8388608, degreeTerms% "03869 1;03870 -1;16202 -1;16212 -1;16373 -2;16396 -2;16640 -1;16672 -1;16833 -2;16858 -2;17196 -4;17235 -4;17417 -2;17451 -2;17496 -1;17515 -1;17591 -2;17622 -2;17635 -1;17652 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-4669) 8388608, degreeTerms% "03869 1;03870 -1;16202 -1;16212 -1;16373 -2;16396 -2;16640 -1;16672 -1;16833 -2;16858 -2;17196 -4;17235 -4;17417 -2;17451 -2;17496 -1;17515 -1;17591 -2;17622 -2;17635 -1;17652 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[2, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00010 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4495969) 67108864, degreeTerms% "00010 1;00011 -1;00042 -1;00090 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00011 P001.0441;00042 P001.0442;00090 P001.0443"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4495969) 67108864, degreeTerms% "00010 1;00011 -1;00042 -1;00090 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00034 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1436641) 16777216, degreeTerms% "00034 1;00036 -1;00179 -1;00298 -1;00488 -1;00600 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00036 P001.0442;00179 P001.0444;00298 P001.0445;00488 P001.0446;00600 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00034 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1001271) 67108864, degreeTerms% "00034 1;00042 -1;00132 -1;00298 -1;00413 -1;00600 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00042 P001.0442;00132 P001.0448;00298 P001.0445;00413 P001.0449;00600 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00034 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-11261011) 67108864, degreeTerms% "00034 1;00035 -1;00237 -1;00488 -1;00413 -1;00600 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00035 P001.0442;00237 P001.0450;00413 P001.0449;00488 P001.0446;00600 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00123 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2034417) 33554432, degreeTerms% "00123 1;00125 -1;00759 -1;00886 -1;01281 -2;01529 -2;01700 -1;01781 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00125 P001.0448;00759 P001.0596;00886 P001.0585;01281 P001.0597;01529 P001.0587;01281 P001.0593;01529 P001.0589;01700 P001.0595;01781 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00123 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-363203) 8388608, degreeTerms% "00123 1;00132 -1;00732 -1;00886 -1;00946 -2;01529 -2;01622 -1;01781 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00132 P001.0448;00732 P003.1205;00886 P001.0585;00946 P001.0586;01529 P001.0587;00946 P003.1206;01529 P001.0589;01622 P001.0590;01781 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00123 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (122233) 8388608, degreeTerms% "00123 1;00124 -1;00807 -1;01281 -1;00946 -1;01529 -1;01374 -1;01700 -1;01622 -1;01781 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00124 P001.0471;00807 P001.0598;00946 P001.0586;01281 P001.0597;01529 P001.0587;01374 P001.0594;01622 P001.0590;01700 P001.0595;01781 P001.0591"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (122233) 8388608, degreeTerms% "00123 1;00124 -1;00807 -1;01281 -1;00946 -1;01529 -1;01374 -1;01700 -1;01622 -1;01781 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3362991) 67108864, degreeTerms% "00177 1;00179 -1;00763 -1;01119 -1;01290 -1;02047 -2;01846 -1;02637 -1;03029 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00179 P001.0451;00763 P001.0452;01119 P001.0453;01290 P001.0454;02047 P001.0455;01846 P001.0456;02047 P001.0457;02637 P001.0458;03029 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3362991) 67108864, degreeTerms% "00177 1;00179 -1;00763 -1;01119 -1;01846 -1;02047 -2;01290 -1;02637 -1;03029 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00179 P001.0451;00763 P001.0452;01119 P001.0453;01290 P001.0454;02047 P001.0455;01846 P001.0456;02047 P001.0457;02637 P001.0458;03029 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-938783) 33554432, degreeTerms% "00177 1;00178 -1;01015 -1;01290 -1;01846 -1;02047 -1;02525 -1;02637 -2;03029 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00178 P001.0451;01015 P001.0460;01290 P001.0454;01846 P001.0461;02047 P001.0455;02525 P001.0462;02637 P001.0458;02637 P001.0463;03029 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-938783) 33554432, degreeTerms% "00177 1;00178 -1;01015 -1;01846 -1;01290 -1;02047 -1;02525 -1;02637 -2;03029 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00178 P001.0451;01015 P001.0460;01290 P001.0454;01846 P001.0461;02047 P001.0455;02525 P001.0462;02637 P001.0458;02637 P001.0463;03029 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (616447) 33554432, degreeTerms% "00756 1;00759 -1;03875 -1;03971 -1;04993 -2;05218 -2;07410 -1;07500 -1;04495 -1;04564 -1;06211 -2;06463 -2;07825 -1;08025 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00759 P001.0452;03875 P001.0509;03971 P001.0502;04495 P001.0510;04564 P001.0504;04993 P001.0487;05218 P001.0488;06211 P001.0491;06463 P001.0492;04993 P001.0511;05218 P001.0506;06211 P001.0512;06463 P001.0508;07410 P001.0495;07500 P001.0496;07825 P001.0499;08025 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1616183) 33554432, degreeTerms% "00756 1;00763 -1;03798 -1;03971 -1;04755 -2;05218 -2;07132 -1;07500 -1;04071 -1;04564 -1;05542 -2;06463 -2;07650 -1;08025 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00763 P001.0452;03798 P001.0501;03971 P001.0502;04071 P001.0503;04564 P001.0504;04755 P001.0486;05218 P001.0488;05542 P001.0490;06463 P001.0492;04755 P001.0505;05218 P001.0506;05542 P001.0507;06463 P001.0508;07132 P001.0494;07500 P001.0496;07650 P001.0498;08025 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-375307) 16777216, degreeTerms% "00756 1;00757 -1;04699 -1;04993 -1;04755 -1;05218 -1;07014 -1;07410 -1;07132 -1;07500 -1;05412 -1;06211 -1;05542 -1;06463 -1;07566 -1;07825 -1;07650 -1;08025 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00757 P001.0484;04699 P001.0522;04755 P001.0486;04993 P001.0487;05218 P001.0488;05412 P004.1302;05542 P001.0490;06211 P001.0491;06463 P001.0492;07014 P001.0493;07132 P001.0494;07410 P001.0495;07500 P001.0496;07566 P001.0497;07650 P001.0498;07825 P001.0499;08025 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows01776
end
