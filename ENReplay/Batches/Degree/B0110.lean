module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5275135) 67108864, degreeTerms% "02496 1;02499 -1;06203 -1;12410 -1;07403 -1;12499 -1;09734 -2;12987 -2;10206 -2;13346 -2;13025 -1;14534 -1;13384 -1;14595 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02499 P003.1073;06203 P003.1099;07403 R004.1460;09734 P003.1091;10206 P003.1077;12410 P003.1100;12499 R004.1459;12987 P003.1093;13346 P003.1081;09734 P003.1110;10206 P003.1107;13025 P003.1095;13384 P003.1085;12987 P003.1102;13346 P003.1088;14534 P003.1097;14595 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1395875) 67108864, degreeTerms% "06201 1;06206 -1;16549 -1;17320 -1;18675 -2;19604 -2;22951 -1;23327 -1;22144 -1;24322 -1;25917 -2;26836 -2;30484 -1;30974 -1;25153 -1;25235 -1;28310 -2;28430 -2;31375 -1;31730 -1;32127 -1;32586 -1;32707 -2;32851 -2;32957 -1;33084 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06206 R004.1383;16549 R004.1384;17320 R004.1385;18675 R004.1386;19604 R004.1387;18675 R004.1388;19604 R004.1389;22951 R004.1390;23327 R004.1391;22144 R004.1392;24322 R004.1393;25917 R004.1394;26836 R004.1395;25917 R004.1396;26836 R004.1397;30484 R004.1398;30974 R004.1399;25153 R004.1447;25235 R004.1401;28310 R004.1448;28430 R004.1403;28310 R004.1449;28430 R004.1405;31375 R004.1406;31730 R004.1407;32127 R004.1408;32586 R004.1409;32707 R004.1410;32851 R004.1411;32707 R004.1412;32851 R004.1413;32957 R004.1414;33084 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-18839) 67108864, degreeTerms% "06201 1;06205 -1;16772 -1;17320 -1;19433 -2;19604 -2;23239 -1;23327 -1;24211 -1;24322 -1;26594 -2;26836 -2;30938 -1;30974 -1;24598 -1;25235 -1;27607 -2;28430 -2;31697 -1;31730 -1;32551 -1;32586 -1;32773 -2;32851 -2;33015 -1;33084 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06205 R004.1383;16772 R004.1416;17320 R004.1385;19433 R004.1417;19604 R004.1387;19433 R004.1418;19604 R004.1389;23239 R004.1419;23327 R004.1391;24211 R004.1420;24322 R004.1393;26594 R004.1421;26836 R004.1395;26594 R004.1422;26836 R004.1397;30938 R004.1423;30974 R004.1399;24598 R004.1424;25235 R004.1401;27607 R004.1425;28430 R004.1403;27607 R004.1426;28430 R004.1405;31697 R004.1427;31730 R004.1407;32551 R004.1428;32586 R004.1409;32773 R004.1429;32851 R004.1411;32773 R004.1430;32851 R004.1413;33015 R004.1431;33084 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-84749) 33554432, degreeTerms% "06201 1;06204 -1;18394 -1;18675 -1;19433 -1;19604 -1;22705 -1;22951 -1;23239 -1;23327 -1;25773 -1;25917 -1;26594 -1;26836 -1;30455 -1;30484 -1;30938 -1;30974 -1;27440 -1;28310 -1;27607 -1;28430 -1;31348 -1;31375 -1;31697 -1;31730 -1;32641 -1;32707 -1;32773 -1;32851 -1;32899 -1;32957 -1;33015 -1;33084 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06204 R004.1432;18394 R004.1455;18675 R004.1386;19433 R004.1417;19604 R004.1387;22705 R004.1434;22951 R004.1390;23239 R004.1419;23327 R004.1391;25773 R004.1435;25917 R004.1394;26594 R004.1421;26836 R004.1395;30455 R004.1436;30484 R004.1398;30938 R004.1423;30974 R004.1399;27440 R004.1456;28310 R004.1448;27607 R004.1425;28430 R004.1403;31348 R004.1438;31375 R004.1406;31697 R004.1427;31730 R004.1407;32641 R004.1439;32707 R004.1410;32773 R004.1429;32851 R004.1411;32899 R004.1440;32957 R004.1414;33015 R004.1431;33084 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-84749) 33554432, degreeTerms% "06201 1;06204 -1;18394 -1;18675 -1;19433 -1;19604 -1;22705 -1;22951 -1;23239 -1;23327 -1;25773 -1;25917 -1;26594 -1;26836 -1;30455 -1;30484 -1;30938 -1;30974 -1;27440 -1;28310 -1;27607 -1;28430 -1;31348 -1;31375 -1;31697 -1;31730 -1;32641 -1;32707 -1;32773 -1;32851 -1;32899 -1;32957 -1;33015 -1;33084 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1244363) 67108864, degreeTerms% "06201 1;06203 -1;21784 -1;22144 -1;24211 -1;24322 -1;25773 -2;25917 -2;26594 -2;26836 -2;30455 -1;30484 -1;30938 -1;30974 -1;32081 -1;32127 -1;32551 -1;32586 -1;32641 -2;32707 -2;32773 -2;32851 -2;32899 -1;32957 -1;33015 -1;33084 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06203 R004.1383;21784 R004.1441;22144 R004.1392;24211 R004.1420;24322 R004.1393;25773 R004.1435;25917 R004.1394;26594 R004.1421;26836 R004.1395;25773 R004.1442;25917 R004.1396;26594 R004.1422;26836 R004.1397;30455 R004.1436;30484 R004.1398;30938 R004.1423;30974 R004.1399;32081 R004.1452;32127 R004.1408;32551 R004.1428;32586 R004.1409;32641 R004.1439;32707 R004.1410;32773 R004.1429;32851 R004.1411;32641 R004.1444;32707 R004.1412;32773 R004.1430;32851 R004.1413;32899 R004.1440;32957 R004.1414;33015 R004.1431;33084 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06201 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-8199) 4194304, degreeTerms% "06201 1;06202 -1;24174 -1;25153 -1;24598 -1;25235 -1;27440 -2;28310 -2;27607 -2;28430 -2;31348 -1;31375 -1;31697 -1;31730 -1;32081 -1;32127 -1;32551 -1;32586 -1;32641 -2;32707 -2;32773 -2;32851 -2;32899 -1;32957 -1;33015 -1;33084 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06202 R004.1383;24174 R004.1445;25153 R004.1447;24598 R004.1424;25235 R004.1401;27440 R004.1456;28310 R004.1448;27607 R004.1425;28430 R004.1403;27440 R004.1458;28310 R004.1449;27607 R004.1426;28430 R004.1405;31348 R004.1438;31375 R004.1406;31697 R004.1427;31730 R004.1407;32081 R004.1452;32127 R004.1408;32551 R004.1428;32586 R004.1409;32641 R004.1439;32707 R004.1410;32773 R004.1429;32851 R004.1411;32641 R004.1444;32707 R004.1412;32773 R004.1430;32851 R004.1413;32899 R004.1440;32957 R004.1414;33015 R004.1431;33084 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (429091) 67108864, degreeTerms% "02623 1;02625 -1;06213 -1;07826 -1;09617 -1;10625 -1;10280 -1;11201 -1;13464 -1;13970 -1;12547 -1;12963 -1;12877 -1;13724 -1;14679 -1;14860 -1;14827 -1;15071 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02625 P000.0000;06213 P000.0001;09617 P000.0002;07826 P000.0003;10625 P000.0004;12547 P000.0005;12877 P000.0006;12963 P000.0007;13724 P000.0008;10280 P000.0009;13464 P000.0010;11201 P000.0011;13970 P000.0012;14679 P000.0033;14827 P000.0014;14860 P000.0031;15071 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2287273) 67108864, degreeTerms% "02623 1;02632 -1;05648 -1;07826 -1;07650 -1;10625 -1;10034 -1;11201 -1;13106 -1;13970 -1;09709 -1;12963 -1;10532 -1;13724 -1;13567 -1;14860 -1;13934 -1;15071 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02632 P000.0000;05648 P000.0029;07650 P000.0026;09709 P000.0030;10532 P000.0028;07826 P000.0003;10625 P000.0004;12963 P000.0007;13724 P000.0008;10034 P000.0019;13106 P000.0020;13567 P000.0023;13934 P000.0024;11201 P000.0011;13970 P000.0012;14860 P000.0031;15071 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2559) 65536, degreeTerms% "02623 1;02637 -1;05542 -1;09617 -1;07650 -1;10625 -1;09906 -1;13464 -1;13106 -1;13970 -1;07783 -1;12877 -1;10532 -1;13724 -1;11171 -1;14827 -1;13934 -1;15071 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02637 P000.0000;05542 P000.0025;07650 P000.0026;07783 P000.0027;10532 P000.0028;09617 P000.0002;10625 P000.0004;12877 P000.0006;13724 P000.0008;09906 P000.0018;13106 P000.0020;11171 P000.0022;13934 P000.0024;13464 P000.0010;13970 P000.0012;14827 P000.0014;15071 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-164213) 8388608, degreeTerms% "02623 1;02624 -1;08315 -1;10280 -1;10034 -1;11201 -1;09906 -1;13464 -1;13106 -1;13970 -1;10400 -1;14679 -1;13567 -1;14860 -1;11171 -1;14827 -1;13934 -1;15071 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02624 P000.0000;08315 P000.0017;09906 P000.0018;10034 P000.0019;13106 P000.0020;10400 P000.0021;11171 P000.0022;13567 P000.0023;13934 P000.0024;10280 P000.0009;13464 P000.0010;11201 P000.0011;13970 P000.0012;14679 P000.0033;14827 P000.0014;14860 P000.0031;15071 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02623 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1888193) 67108864, degreeTerms% "02623 1;02628 -1;06384 -1;12547 -1;09709 -1;12963 -1;07783 -1;12877 -1;10532 -1;13724 -1;10400 -1;14679 -1;13567 -1;14860 -1;11171 -1;14827 -1;13934 -1;15071 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02628 P000.0000;06384 P000.0032;07783 P000.0027;09709 P000.0030;10532 P000.0028;12547 P000.0005;12877 P000.0006;12963 P000.0007;13724 P000.0008;10400 P000.0021;11171 P000.0022;13567 P000.0023;13934 P000.0024;14679 P000.0033;14827 P000.0014;14860 P000.0031;15071 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-927453) 67108864, degreeTerms% "06207 1;06213 -1;16550 -1;17321 -1;18633 -1;19605 -1;18709 -1;19726 -1;22955 -1;23328 -1;22190 -1;24325 -1;25865 -1;26839 -1;26292 -1;27063 -1;30530 -1;31029 -1;25164 -1;25372 -1;28322 -1;29014 -1;28543 -1;29214 -1;31418 -1;31781 -1;32165 -1;32653 -1;33127 -1;33277 -1;33343 -1;33490 -1;33634 -1;33803 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06213 R004.1464;16550 R004.1465;17321 R004.1466;18633 R004.1467;19605 R004.1468;18709 R004.1469;19726 R004.1470;22955 R004.1471;23328 R004.1472;22190 R004.1473;24325 R004.1474;25865 R004.1475;26839 R004.1476;26292 R004.1477;27063 R004.1478;30530 R004.1479;31029 R004.1480;25164 R004.1481;25372 R004.1482;28322 R004.1483;29014 R004.1484;28543 R004.1485;29214 R004.1486;31418 R004.1487;31781 R004.1488;32165 R004.1489;32653 R004.1490;33127 R004.1491;33277 R004.1492;33343 R004.1493;33490 R004.1494;33634 R004.1495;33803 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1472323) 33554432, degreeTerms% "06207 1;06212 -1;16959 -1;17321 -1;19435 -1;19605 -1;19505 -1;19726 -1;23241 -1;23328 -1;24212 -1;24325 -1;26597 -1;26839 -1;26983 -1;27063 -1;30975 -1;31029 -1;24916 -1;25372 -1;27847 -1;29014 -1;29082 -1;29214 -1;31731 -1;31781 -1;32587 -1;32653 -1;33199 -1;33277 -1;33412 -1;33490 -1;33712 -1;33803 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06212 R004.1464;16959 R004.1497;17321 R004.1466;19435 R004.1498;19605 R004.1468;19505 R004.1499;19726 R004.1470;23241 R004.1500;23328 R004.1472;24212 R004.1501;24325 R004.1474;26597 R004.1502;26839 R004.1476;26983 R004.1503;27063 R004.1478;30975 R004.1504;31029 R004.1480;24916 R004.1505;25372 R004.1482;27847 R004.1506;29014 R004.1484;29082 R004.1507;29214 R004.1486;31731 R004.1508;31781 R004.1488;32587 R004.1509;32653 R004.1490;33199 R004.1510;33277 R004.1492;33412 R004.1511;33490 R004.1494;33712 R004.1512;33803 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1694405) 33554432, degreeTerms% "06207 1;06211 -1;18019 -1;18633 -1;19435 -1;19605 -1;22709 -1;22955 -1;23241 -1;23328 -1;24756 -1;25865 -1;26597 -1;26839 -1;30485 -1;30530 -1;30975 -1;31029 -1;27474 -1;28322 -1;27847 -1;29014 -1;31376 -1;31418 -1;31731 -1;31781 -1;33085 -1;33127 -1;33199 -1;33277 -1;33556 -1;33634 -1;33712 -1;33803 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06211 R004.1464;18019 R004.1513;18633 R004.1467;19435 R004.1498;19605 R004.1468;22709 R004.1514;22955 R004.1471;23241 R004.1500;23328 R004.1472;24756 R004.1515;25865 R004.1475;26597 R004.1502;26839 R004.1476;30485 R004.1516;30530 R004.1479;30975 R004.1504;31029 R004.1480;27474 R004.1517;28322 R004.1483;27847 R004.1506;29014 R004.1484;31376 R004.1518;31418 R004.1487;31731 R004.1508;31781 R004.1488;33085 R004.1519;33127 R004.1491;33199 R004.1510;33277 R004.1492;33556 R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2860781) 33554432, degreeTerms% "06207 1;06210 -1;18431 -1;18709 -1;19505 -1;19726 -1;22709 -1;22955 -1;23241 -1;23328 -1;26070 -1;26292 -1;26983 -1;27063 -1;30485 -1;30530 -1;30975 -1;31029 -1;28433 -1;28543 -1;29082 -1;29214 -1;31376 -1;31418 -1;31731 -1;31781 -1;33305 -1;33343 -1;33412 -1;33490 -1;33556 -1;33634 -1;33712 -1;33803 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06210 R004.1464;18431 R004.1521;18709 R004.1469;19505 R004.1499;19726 R004.1470;22709 R004.1514;22955 R004.1471;23241 R004.1500;23328 R004.1472;26070 R004.1522;26292 R004.1477;26983 R004.1503;27063 R004.1478;30485 R004.1516;30530 R004.1479;30975 R004.1504;31029 R004.1480;28433 R004.1523;28543 R004.1485;29082 R004.1507;29214 R004.1486;31376 R004.1518;31418 R004.1487;31731 R004.1508;31781 R004.1488;33305 R004.1524;33343 R004.1493;33412 R004.1511;33490 R004.1494;33556 R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows07040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-682475) 33554432, degreeTerms% "06207 1;06209 -1;21806 -1;22190 -1;24212 -1;24325 -1;24756 -1;25865 -1;26597 -1;26839 -1;26070 -1;26292 -1;26983 -1;27063 -1;30485 -1;30530 -1;30975 -1;31029 -1;32128 -1;32165 -1;32587 -1;32653 -1;33085 -1;33127 -1;33199 -1;33277 -1;33305 -1;33343 -1;33412 -1;33490 -1;33556 -1;33634 -1;33712 -1;33803 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06209 R004.1464;21806 R004.1525;22190 R004.1473;24212 R004.1501;24325 R004.1474;24756 R004.1515;25865 R004.1475;26597 R004.1502;26839 R004.1476;26070 R004.1522;26292 R004.1477;26983 R004.1503;27063 R004.1478;30485 R004.1516;30530 R004.1479;30975 R004.1504;31029 R004.1480;32128 R004.1526;32165 R004.1489;32587 R004.1509;32653 R004.1490;33085 R004.1519;33127 R004.1491;33199 R004.1510;33277 R004.1492;33305 R004.1524;33343 R004.1493;33412 R004.1511;33490 R004.1494;33556 R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06207 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6100647) 67108864, degreeTerms% "06207 1;06208 -1;24701 -1;25164 -1;24916 -1;25372 -1;27474 -1;28322 -1;27847 -1;29014 -1;28433 -1;28543 -1;29082 -1;29214 -1;31376 -1;31418 -1;31731 -1;31781 -1;32128 -1;32165 -1;32587 -1;32653 -1;33085 -1;33127 -1;33199 -1;33277 -1;33305 -1;33343 -1;33412 -1;33490 -1;33556 -1;33634 -1;33712 -1;33803 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06208 R004.1464;24701 R004.1527;25164 R004.1481;24916 R004.1505;25372 R004.1482;27474 R004.1517;28322 R004.1483;27847 R004.1506;29014 R004.1484;28433 R004.1523;28543 R004.1485;29082 R004.1507;29214 R004.1486;31376 R004.1518;31418 R004.1487;31731 R004.1508;31781 R004.1488;32128 R004.1526;32165 R004.1489;32587 R004.1509;32653 R004.1490;33085 R004.1519;33127 R004.1491;33199 R004.1510;33277 R004.1492;33305 R004.1524;33343 R004.1493;33412 R004.1511;33490 R004.1494;33556 R004.1520;33634 R004.1495;33712 R004.1512;33803 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-623013) 33554432, degreeTerms% "02699 1;02701 -1;06220 -1;07833 -1;09643 -1;10653 -1;10287 -1;11214 -1;13478 -1;13983 -1;12527 -1;12976 -1;12911 -1;13764 -1;14665 -1;14866 -1;14845 -1;15097 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02701 P000.0000;06220 P000.0001;09643 P000.0002;07833 P000.0003;10653 P000.0004;12527 P000.0043;12911 P000.0006;12976 P000.0007;13764 P000.0008;10287 P000.0034;13478 P000.0010;11214 P000.0011;13983 P000.0012;14665 P000.0013;14845 P000.0014;14866 P000.0015;15097 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-394139) 33554432, degreeTerms% "02699 1;02708 -1;05662 -1;07833 -1;07674 -1;10653 -1;10041 -1;11214 -1;13116 -1;13983 -1;09722 -1;12976 -1;10574 -1;13764 -1;13574 -1;14866 -1;13947 -1;15097 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02708 P000.0000;05662 P000.0029;07674 P000.0026;09722 P000.0030;10574 P000.0028;07833 P000.0003;10653 P000.0004;12976 P000.0007;13764 P000.0008;10041 P000.0019;13116 P000.0020;13574 P000.0023;13947 P000.0024;11214 P000.0011;13983 P000.0012;14866 P000.0015;15097 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2143463) 67108864, degreeTerms% "02699 1;02713 -1;05577 -1;09643 -1;07674 -1;10653 -1;09941 -1;13478 -1;13116 -1;13983 -1;07803 -1;12911 -1;10574 -1;13764 -1;11184 -1;14845 -1;13947 -1;15097 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02713 P000.0000;05577 P000.0025;07674 P000.0026;07803 P000.0027;10574 P000.0028;09643 P000.0002;10653 P000.0004;12911 P000.0006;13764 P000.0008;09941 P000.0018;13116 P000.0020;11184 P000.0022;13947 P000.0024;13478 P000.0010;13983 P000.0012;14845 P000.0014;15097 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1968795) 67108864, degreeTerms% "02699 1;02700 -1;08327 -1;10287 -1;10041 -1;11214 -1;09941 -1;13478 -1;13116 -1;13983 -1;10349 -1;14665 -1;13574 -1;14866 -1;11184 -1;14845 -1;13947 -1;15097 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02700 P000.0000;08327 P000.0017;09941 P000.0018;10041 P000.0019;13116 P000.0020;10349 P000.0040;11184 P000.0022;13574 P000.0023;13947 P000.0024;10287 P000.0034;13478 P000.0010;11214 P000.0011;13983 P000.0012;14665 P000.0013;14845 P000.0014;14866 P000.0015;15097 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02699 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1672009) 67108864, degreeTerms% "02699 1;02704 -1;06286 -1;12527 -1;09722 -1;12976 -1;07803 -1;12911 -1;10574 -1;13764 -1;10349 -1;14665 -1;13574 -1;14866 -1;11184 -1;14845 -1;13947 -1;15097 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02704 P000.0000;06286 P000.0032;07803 P000.0027;09722 P000.0030;10574 P000.0028;12527 P000.0043;12911 P000.0006;12976 P000.0007;13764 P000.0008;10349 P000.0040;11184 P000.0022;13574 P000.0023;13947 P000.0024;14665 P000.0013;14845 P000.0014;14866 P000.0015;15097 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (32557) 4194304, degreeTerms% "06214 1;06220 -1;16551 -1;17322 -1;18634 -1;19607 -1;18710 -1;19728 -1;22957 -1;23330 -1;22182 -1;24326 -1;25866 -1;26841 -1;26284 -1;27064 -1;30531 -1;31030 -1;25165 -1;25374 -1;28324 -1;29016 -1;28545 -1;29216 -1;31419 -1;31782 -1;32166 -1;32654 -1;33128 -1;33278 -1;33344 -1;33491 -1;33635 -1;33804 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06220 R004.1464;16551 R004.1465;17322 R004.1466;18634 R004.1467;19607 R004.1468;18710 R004.1528;19728 R004.1470;22957 R004.1471;23330 R004.1472;22182 R004.1473;24326 R004.1474;25866 R004.1475;26841 R004.1476;26284 R004.1529;27064 R004.1478;30531 R004.1479;31030 R004.1480;25165 R004.1481;25374 R004.1482;28324 R004.1483;29016 R004.1484;28545 R004.1485;29216 R004.1486;31419 R004.1487;31782 R004.1488;32166 R004.1489;32654 R004.1490;33128 R004.1491;33278 R004.1492;33344 R004.1493;33491 R004.1494;33635 R004.1495;33804 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (986715) 33554432, degreeTerms% "06214 1;06219 -1;16960 -1;17322 -1;19436 -1;19607 -1;19506 -1;19728 -1;23242 -1;23330 -1;24213 -1;24326 -1;26598 -1;26841 -1;26984 -1;27064 -1;30976 -1;31030 -1;24918 -1;25374 -1;27849 -1;29016 -1;29084 -1;29216 -1;31732 -1;31782 -1;32588 -1;32654 -1;33200 -1;33278 -1;33413 -1;33491 -1;33713 -1;33804 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06219 R004.1464;16960 R004.1497;17322 R004.1466;19436 R004.1498;19607 R004.1468;19506 R004.1499;19728 R004.1470;23242 R004.1500;23330 R004.1472;24213 R004.1501;24326 R004.1474;26598 R004.1502;26841 R004.1476;26984 R004.1530;27064 R004.1478;30976 R004.1504;31030 R004.1480;24918 R004.1505;25374 R004.1482;27849 R004.1506;29016 R004.1484;29084 R004.1507;29216 R004.1486;31732 R004.1531;31782 R004.1488;32588 R004.1509;32654 R004.1490;33200 R004.1510;33278 R004.1492;33413 R004.1511;33491 R004.1494;33713 R004.1512;33804 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2402393) 33554432, degreeTerms% "06214 1;06218 -1;18023 -1;18634 -1;19436 -1;19607 -1;22710 -1;22957 -1;23242 -1;23330 -1;24760 -1;25866 -1;26598 -1;26841 -1;30486 -1;30531 -1;30976 -1;31030 -1;27481 -1;28324 -1;27849 -1;29016 -1;31377 -1;31419 -1;31732 -1;31782 -1;33086 -1;33128 -1;33200 -1;33278 -1;33557 -1;33635 -1;33713 -1;33804 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06218 R004.1464;18023 R004.1513;18634 R004.1467;19436 R004.1498;19607 R004.1468;22710 R004.1514;22957 R004.1471;23242 R004.1500;23330 R004.1472;24760 R004.1515;25866 R004.1475;26598 R004.1502;26841 R004.1476;30486 R004.1516;30531 R004.1479;30976 R004.1504;31030 R004.1480;27481 R004.1517;28324 R004.1483;27849 R004.1506;29016 R004.1484;31377 R004.1532;31419 R004.1487;31732 R004.1531;31782 R004.1488;33086 R004.1519;33128 R004.1491;33200 R004.1510;33278 R004.1492;33557 R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3739659) 67108864, degreeTerms% "06214 1;06217 -1;18432 -1;18710 -1;19506 -1;19728 -1;22710 -1;22957 -1;23242 -1;23330 -1;26062 -1;26284 -1;26984 -1;27064 -1;30486 -1;30531 -1;30976 -1;31030 -1;28435 -1;28545 -1;29084 -1;29216 -1;31377 -1;31419 -1;31732 -1;31782 -1;33306 -1;33344 -1;33413 -1;33491 -1;33557 -1;33635 -1;33713 -1;33804 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06217 R004.1464;18432 R004.1521;18710 R004.1528;19506 R004.1499;19728 R004.1470;22710 R004.1514;22957 R004.1471;23242 R004.1500;23330 R004.1472;26062 R004.1522;26284 R004.1529;26984 R004.1530;27064 R004.1478;30486 R004.1516;30531 R004.1479;30976 R004.1504;31030 R004.1480;28435 R004.1523;28545 R004.1485;29084 R004.1507;29216 R004.1486;31377 R004.1532;31419 R004.1487;31732 R004.1531;31782 R004.1488;33306 R004.1524;33344 R004.1493;33413 R004.1511;33491 R004.1494;33557 R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3946153) 33554432, degreeTerms% "06214 1;06216 -1;21802 -1;22182 -1;24213 -1;24326 -1;24760 -1;25866 -1;26598 -1;26841 -1;26062 -1;26284 -1;26984 -1;27064 -1;30486 -1;30531 -1;30976 -1;31030 -1;32129 -1;32166 -1;32588 -1;32654 -1;33086 -1;33128 -1;33200 -1;33278 -1;33306 -1;33344 -1;33413 -1;33491 -1;33557 -1;33635 -1;33713 -1;33804 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06216 R004.1464;21802 R004.1525;22182 R004.1473;24213 R004.1501;24326 R004.1474;24760 R004.1515;25866 R004.1475;26598 R004.1502;26841 R004.1476;26062 R004.1522;26284 R004.1529;26984 R004.1530;27064 R004.1478;30486 R004.1516;30531 R004.1479;30976 R004.1504;31030 R004.1480;32129 R004.1526;32166 R004.1489;32588 R004.1509;32654 R004.1490;33086 R004.1519;33128 R004.1491;33200 R004.1510;33278 R004.1492;33306 R004.1524;33344 R004.1493;33413 R004.1511;33491 R004.1494;33557 R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06214 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1132701) 8388608, degreeTerms% "06214 1;06215 -1;24702 -1;25165 -1;24918 -1;25374 -1;27481 -1;28324 -1;27849 -1;29016 -1;28435 -1;28545 -1;29084 -1;29216 -1;31377 -1;31419 -1;31732 -1;31782 -1;32129 -1;32166 -1;32588 -1;32654 -1;33086 -1;33128 -1;33200 -1;33278 -1;33306 -1;33344 -1;33413 -1;33491 -1;33557 -1;33635 -1;33713 -1;33804 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06215 R004.1464;24702 R004.1527;25165 R004.1481;24918 R004.1505;25374 R004.1482;27481 R004.1517;28324 R004.1483;27849 R004.1506;29016 R004.1484;28435 R004.1523;28545 R004.1485;29084 R004.1507;29216 R004.1486;31377 R004.1532;31419 R004.1487;31732 R004.1531;31782 R004.1488;32129 R004.1526;32166 R004.1489;32588 R004.1509;32654 R004.1490;33086 R004.1519;33128 R004.1491;33200 R004.1510;33278 R004.1492;33306 R004.1524;33344 R004.1493;33413 R004.1511;33491 R004.1494;33557 R004.1520;33635 R004.1495;33713 R004.1512;33804 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (124771) 8388608, degreeTerms% "06221 1;06227 -1;16552 -1;17323 -1;18636 -1;19608 -1;18711 -1;19729 -1;22958 -1;23331 -1;22192 -1;24327 -1;25868 -1;26842 -1;26293 -1;27065 -1;30532 -1;31031 -1;25156 -1;25373 -1;28323 -1;29015 -1;28544 -1;29215 -1;31420 -1;31783 -1;32167 -1;32655 -1;33129 -1;33279 -1;33345 -1;33492 -1;33636 -1;33805 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06227 R004.1464;16552 R004.1465;17323 R004.1466;18636 R004.1467;19608 R004.1468;18711 R004.1469;19729 R004.1470;22958 R004.1471;23331 R004.1472;22192 R004.1473;24327 R004.1474;25868 R004.1475;26842 R004.1476;26293 R004.1477;27065 R004.1478;30532 R004.1479;31031 R004.1480;25156 R004.1481;25373 R004.1482;28323 R004.1483;29015 R004.1484;28544 R004.1485;29215 R004.1486;31420 R004.1487;31783 R004.1488;32167 R004.1489;32655 R004.1490;33129 R004.1491;33279 R004.1492;33345 R004.1493;33492 R004.1494;33636 R004.1495;33805 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6530337) 67108864, degreeTerms% "06221 1;06226 -1;16961 -1;17323 -1;19437 -1;19608 -1;19507 -1;19729 -1;23243 -1;23331 -1;24214 -1;24327 -1;26599 -1;26842 -1;26985 -1;27065 -1;30977 -1;31031 -1;24917 -1;25373 -1;27848 -1;29015 -1;29083 -1;29215 -1;31732 -1;31783 -1;32589 -1;32655 -1;33201 -1;33279 -1;33414 -1;33492 -1;33714 -1;33805 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06226 R004.1464;16961 R004.1497;17323 R004.1466;19437 R004.1498;19608 R004.1468;19507 R004.1499;19729 R004.1470;23243 R004.1500;23331 R004.1472;24214 R004.1501;24327 R004.1474;26599 R004.1502;26842 R004.1476;26985 R004.1503;27065 R004.1478;30977 R004.1504;31031 R004.1480;24917 R004.1505;25373 R004.1482;27848 R004.1506;29015 R004.1484;29083 R004.1507;29215 R004.1486;31732 R004.1508;31783 R004.1488;32589 R004.1509;32655 R004.1490;33201 R004.1510;33279 R004.1492;33414 R004.1511;33492 R004.1494;33714 R004.1512;33805 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-414757) 8388608, degreeTerms% "06221 1;06225 -1;18024 -1;18636 -1;19437 -1;19608 -1;22711 -1;22958 -1;23243 -1;23331 -1;24763 -1;25868 -1;26599 -1;26842 -1;30487 -1;30532 -1;30977 -1;31031 -1;27479 -1;28323 -1;27848 -1;29015 -1;31377 -1;31420 -1;31732 -1;31783 -1;33087 -1;33129 -1;33201 -1;33279 -1;33558 -1;33636 -1;33714 -1;33805 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06225 R004.1464;18024 R004.1513;18636 R004.1467;19437 R004.1498;19608 R004.1468;22711 R004.1514;22958 R004.1471;23243 R004.1500;23331 R004.1472;24763 R004.1515;25868 R004.1475;26599 R004.1502;26842 R004.1476;30487 R004.1516;30532 R004.1479;30977 R004.1504;31031 R004.1480;27479 R004.1517;28323 R004.1483;27848 R004.1506;29015 R004.1484;31377 R004.1518;31420 R004.1487;31732 R004.1508;31783 R004.1488;33087 R004.1519;33129 R004.1491;33201 R004.1510;33279 R004.1492;33558 R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows07056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2844805) 67108864, degreeTerms% "06221 1;06224 -1;18433 -1;18711 -1;19507 -1;19729 -1;22711 -1;22958 -1;23243 -1;23331 -1;26071 -1;26293 -1;26985 -1;27065 -1;30487 -1;30532 -1;30977 -1;31031 -1;28434 -1;28544 -1;29083 -1;29215 -1;31377 -1;31420 -1;31732 -1;31783 -1;33307 -1;33345 -1;33414 -1;33492 -1;33558 -1;33636 -1;33714 -1;33805 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06224 R004.1464;18433 R004.1521;18711 R004.1469;19507 R004.1499;19729 R004.1470;22711 R004.1514;22958 R004.1471;23243 R004.1500;23331 R004.1472;26071 R004.1522;26293 R004.1477;26985 R004.1503;27065 R004.1478;30487 R004.1516;30532 R004.1479;30977 R004.1504;31031 R004.1480;28434 R004.1523;28544 R004.1485;29083 R004.1507;29215 R004.1486;31377 R004.1518;31420 R004.1487;31732 R004.1508;31783 R004.1488;33307 R004.1524;33345 R004.1493;33414 R004.1511;33492 R004.1494;33558 R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2444071) 33554432, degreeTerms% "06221 1;06223 -1;21807 -1;22192 -1;24214 -1;24327 -1;24763 -1;25868 -1;26599 -1;26842 -1;26071 -1;26293 -1;26985 -1;27065 -1;30487 -1;30532 -1;30977 -1;31031 -1;32130 -1;32167 -1;32589 -1;32655 -1;33087 -1;33129 -1;33201 -1;33279 -1;33307 -1;33345 -1;33414 -1;33492 -1;33558 -1;33636 -1;33714 -1;33805 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06223 R004.1464;21807 R004.1525;22192 R004.1473;24214 R004.1501;24327 R004.1474;24763 R004.1515;25868 R004.1475;26599 R004.1502;26842 R004.1476;26071 R004.1522;26293 R004.1477;26985 R004.1503;27065 R004.1478;30487 R004.1516;30532 R004.1479;30977 R004.1504;31031 R004.1480;32130 R004.1526;32167 R004.1489;32589 R004.1509;32655 R004.1490;33087 R004.1519;33129 R004.1491;33201 R004.1510;33279 R004.1492;33307 R004.1524;33345 R004.1493;33414 R004.1511;33492 R004.1494;33558 R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06221 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5593307) 33554432, degreeTerms% "06221 1;06222 -1;24697 -1;25156 -1;24917 -1;25373 -1;27479 -1;28323 -1;27848 -1;29015 -1;28434 -1;28544 -1;29083 -1;29215 -1;31377 -1;31420 -1;31732 -1;31783 -1;32130 -1;32167 -1;32589 -1;32655 -1;33087 -1;33129 -1;33201 -1;33279 -1;33307 -1;33345 -1;33414 -1;33492 -1;33558 -1;33636 -1;33714 -1;33805 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06222 R004.1464;24697 R004.1527;25156 R004.1481;24917 R004.1505;25373 R004.1482;27479 R004.1517;28323 R004.1483;27848 R004.1506;29015 R004.1484;28434 R004.1523;28544 R004.1485;29083 R004.1507;29215 R004.1486;31377 R004.1518;31420 R004.1487;31732 R004.1508;31783 R004.1488;32130 R004.1526;32167 R004.1489;32589 R004.1509;32655 R004.1490;33087 R004.1519;33129 R004.1491;33201 R004.1510;33279 R004.1492;33307 R004.1524;33345 R004.1493;33414 R004.1511;33492 R004.1494;33558 R004.1520;33636 R004.1495;33714 R004.1512;33805 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-358525) 16777216, degreeTerms% "02568 1;02570 -1;06234 -1;07734 -1;09622 -1;10443 -1;10299 -1;11140 -1;13483 -1;13858 -1;12524 -1;12852 -1;12839 -1;13637 -1;14660 -1;14763 -1;14735 -1;15052 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02570 P000.0000;06234 P000.0001;09622 P003.1154;07734 P000.0003;10443 P000.0004;12524 P000.0005;12839 P000.0006;12852 P000.0007;13637 P000.0008;10299 P000.0009;13483 P000.0045;11140 P000.0011;13858 P000.0012;14660 P003.1155;14735 P000.0014;14763 P000.0015;15052 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2015) 33554432, degreeTerms% "02568 1;02577 -1;05522 -1;07734 -1;07633 -1;10443 -1;09894 -1;11140 -1;13042 -1;13858 -1;09641 -1;12852 -1;10427 -1;13637 -1;13473 -1;14763 -1;13847 -1;15052 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02577 P000.0000;05522 P000.0029;07633 P000.0026;09641 P000.0030;10427 P000.0028;07734 P000.0003;10443 P000.0004;12852 P000.0007;13637 P000.0008;09894 P000.0019;13042 P000.0020;13473 P000.0023;13847 P000.0024;11140 P000.0011;13858 P000.0012;14763 P000.0015;15052 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-988455) 67108864, degreeTerms% "02568 1;02582 -1;05500 -1;09622 -1;07633 -1;10443 -1;09864 -1;13483 -1;13042 -1;13858 -1;07725 -1;12839 -1;10427 -1;13637 -1;11129 -1;14735 -1;13847 -1;15052 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02582 P000.0000;05500 P000.0025;07633 P000.0026;07725 P000.0027;10427 P000.0028;09622 P003.1154;10443 P000.0004;12839 P000.0006;13637 P000.0008;09864 P000.0018;13042 P000.0020;11129 P000.0022;13847 P000.0024;13483 P000.0045;13858 P000.0012;14735 P000.0014;15052 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-84591) 8388608, degreeTerms% "02568 1;02569 -1;08303 -1;10299 -1;09894 -1;11140 -1;09864 -1;13483 -1;13042 -1;13858 -1;10381 -1;14660 -1;13473 -1;14763 -1;11129 -1;14735 -1;13847 -1;15052 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02569 P000.0000;08303 P000.0017;09864 P000.0018;09894 P000.0019;13042 P000.0020;10381 P000.0021;11129 P000.0022;13473 P000.0023;13847 P000.0024;10299 P000.0009;13483 P000.0045;11140 P000.0011;13858 P000.0012;14660 P003.1155;14735 P000.0014;14763 P000.0015;15052 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02568 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1782059) 67108864, degreeTerms% "02568 1;02573 -1;06349 -1;12524 -1;09641 -1;12852 -1;07725 -1;12839 -1;10427 -1;13637 -1;10381 -1;14660 -1;13473 -1;14763 -1;11129 -1;14735 -1;13847 -1;15052 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02573 P000.0000;06349 P000.0032;07725 P000.0027;09641 P000.0030;10427 P000.0028;12524 P000.0005;12839 P000.0006;12852 P000.0007;13637 P000.0008;10381 P000.0021;11129 P000.0022;13473 P000.0023;13847 P000.0024;14660 P003.1155;14735 P000.0014;14763 P000.0015;15052 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-499709) 16777216, degreeTerms% "06228 1;06234 -1;16553 -1;17324 -1;18637 -1;19609 -1;18713 -1;19731 -1;22959 -1;23332 -1;22195 -1;24328 -1;25869 -1;26843 -1;26296 -1;27068 -1;30536 -1;31036 -1;25166 -1;25366 -1;28325 -1;29007 -1;28547 -1;29219 -1;31424 -1;31788 -1;32170 -1;32659 -1;33133 -1;33280 -1;33350 -1;33493 -1;33637 -1;33806 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06234 R004.1464;16553 R004.1465;17324 R004.1466;18637 R004.1467;19609 R004.1468;18713 R004.1469;19731 R004.1470;22959 R004.1471;23332 R004.1472;22195 R004.1473;24328 R004.1474;25869 R004.1475;26843 R004.1476;26296 R004.1477;27068 R004.1478;30536 R004.1479;31036 R004.1480;25166 R004.1481;25366 R004.1533;28325 R004.1483;29007 R004.1534;28547 R004.1485;29219 R004.1486;31424 R004.1487;31788 R004.1488;32170 R004.1489;32659 R004.1490;33133 R004.1491;33280 R004.1492;33350 R004.1493;33493 R004.1494;33637 R004.1495;33806 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1171851) 33554432, degreeTerms% "06228 1;06233 -1;16937 -1;17324 -1;19438 -1;19609 -1;19509 -1;19731 -1;23244 -1;23332 -1;24215 -1;24328 -1;26600 -1;26843 -1;26988 -1;27068 -1;30979 -1;31036 -1;24890 -1;25366 -1;27817 -1;29007 -1;29087 -1;29219 -1;31734 -1;31788 -1;32593 -1;32659 -1;33202 -1;33280 -1;33415 -1;33493 -1;33715 -1;33806 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06233 R004.1464;16937 R004.1497;17324 R004.1466;19438 R004.1498;19609 R004.1468;19509 R004.1499;19731 R004.1470;23244 R004.1500;23332 R004.1472;24215 R004.1501;24328 R004.1474;26600 R004.1502;26843 R004.1476;26988 R004.1503;27068 R004.1478;30979 R004.1504;31036 R004.1480;24890 R004.1505;25366 R004.1533;27817 R004.1506;29007 R004.1534;29087 R004.1507;29219 R004.1486;31734 R004.1508;31788 R004.1488;32593 R004.1509;32659 R004.1490;33202 R004.1510;33280 R004.1492;33415 R004.1511;33493 R004.1494;33715 R004.1512;33806 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1013935) 67108864, degreeTerms% "06228 1;06232 -1;18020 -1;18637 -1;19438 -1;19609 -1;22712 -1;22959 -1;23244 -1;23332 -1;24757 -1;25869 -1;26600 -1;26843 -1;30488 -1;30536 -1;30979 -1;31036 -1;27466 -1;28325 -1;27817 -1;29007 -1;31378 -1;31424 -1;31734 -1;31788 -1;33091 -1;33133 -1;33202 -1;33280 -1;33559 -1;33637 -1;33715 -1;33806 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06232 R004.1464;18020 R004.1513;18637 R004.1467;19438 R004.1498;19609 R004.1468;22712 R004.1514;22959 R004.1471;23244 R004.1500;23332 R004.1472;24757 R004.1515;25869 R004.1475;26600 R004.1502;26843 R004.1476;30488 R004.1516;30536 R004.1479;30979 R004.1504;31036 R004.1480;27466 R004.1517;28325 R004.1483;27817 R004.1506;29007 R004.1534;31378 R004.1518;31424 R004.1487;31734 R004.1508;31788 R004.1488;33091 R004.1519;33133 R004.1491;33202 R004.1510;33280 R004.1492;33559 R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-902145) 67108864, degreeTerms% "06228 1;06231 -1;18437 -1;18713 -1;19509 -1;19731 -1;22712 -1;22959 -1;23244 -1;23332 -1;26076 -1;26296 -1;26988 -1;27068 -1;30488 -1;30536 -1;30979 -1;31036 -1;28437 -1;28547 -1;29087 -1;29219 -1;31378 -1;31424 -1;31734 -1;31788 -1;33312 -1;33350 -1;33415 -1;33493 -1;33559 -1;33637 -1;33715 -1;33806 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06231 R004.1464;18437 R004.1521;18713 R004.1469;19509 R004.1499;19731 R004.1470;22712 R004.1514;22959 R004.1471;23244 R004.1500;23332 R004.1472;26076 R004.1522;26296 R004.1477;26988 R004.1503;27068 R004.1478;30488 R004.1516;30536 R004.1479;30979 R004.1504;31036 R004.1480;28437 R004.1523;28547 R004.1485;29087 R004.1507;29219 R004.1486;31378 R004.1518;31424 R004.1487;31734 R004.1508;31788 R004.1488;33312 R004.1524;33350 R004.1493;33415 R004.1511;33493 R004.1494;33559 R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (269367) 67108864, degreeTerms% "06228 1;06230 -1;21810 -1;22195 -1;24215 -1;24328 -1;24757 -1;25869 -1;26600 -1;26843 -1;26076 -1;26296 -1;26988 -1;27068 -1;30488 -1;30536 -1;30979 -1;31036 -1;32133 -1;32170 -1;32593 -1;32659 -1;33091 -1;33133 -1;33202 -1;33280 -1;33312 -1;33350 -1;33415 -1;33493 -1;33559 -1;33637 -1;33715 -1;33806 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06230 R004.1464;21810 R004.1525;22195 R004.1473;24215 R004.1501;24328 R004.1474;24757 R004.1515;25869 R004.1475;26600 R004.1502;26843 R004.1476;26076 R004.1522;26296 R004.1477;26988 R004.1503;27068 R004.1478;30488 R004.1516;30536 R004.1479;30979 R004.1504;31036 R004.1480;32133 R004.1526;32170 R004.1489;32593 R004.1509;32659 R004.1490;33091 R004.1519;33133 R004.1491;33202 R004.1510;33280 R004.1492;33312 R004.1524;33350 R004.1493;33415 R004.1511;33493 R004.1494;33559 R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06228 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-426851) 16777216, degreeTerms% "06228 1;06229 -1;24679 -1;25166 -1;24890 -1;25366 -1;27466 -1;28325 -1;27817 -1;29007 -1;28437 -1;28547 -1;29087 -1;29219 -1;31378 -1;31424 -1;31734 -1;31788 -1;32133 -1;32170 -1;32593 -1;32659 -1;33091 -1;33133 -1;33202 -1;33280 -1;33312 -1;33350 -1;33415 -1;33493 -1;33559 -1;33637 -1;33715 -1;33806 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06229 R004.1464;24679 R004.1527;25166 R004.1481;24890 R004.1505;25366 R004.1533;27466 R004.1517;28325 R004.1483;27817 R004.1506;29007 R004.1534;28437 R004.1523;28547 R004.1485;29087 R004.1507;29219 R004.1486;31378 R004.1518;31424 R004.1487;31734 R004.1508;31788 R004.1488;32133 R004.1526;32170 R004.1489;32593 R004.1509;32659 R004.1490;33091 R004.1519;33133 R004.1491;33202 R004.1510;33280 R004.1492;33312 R004.1524;33350 R004.1493;33415 R004.1511;33493 R004.1494;33559 R004.1520;33637 R004.1495;33715 R004.1512;33806 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3014397) 67108864, degreeTerms% "02678 1;02680 -1;06241 -1;07766 -1;09664 -1;10590 -1;10292 -1;11100 -1;13490 -1;13912 -1;12562 -1;12938 -1;12904 -1;13743 -1;14674 -1;14809 -1;14852 -1;15090 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02680 P000.0000;06241 P000.0001;09664 P000.0002;07766 P000.0003;10590 P000.0004;12562 P000.0005;12904 P000.0006;12938 P000.0007;13743 P000.0008;10292 P000.0009;13490 P000.0010;11100 P000.0011;13912 P000.0012;14674 P000.0041;14852 P000.0014;14809 P000.0015;15090 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1039353) 67108864, degreeTerms% "02678 1;02687 -1;05599 -1;07766 -1;07668 -1;10590 -1;09845 -1;11100 -1;13080 -1;13912 -1;09695 -1;12938 -1;10560 -1;13743 -1;13586 -1;14809 -1;13959 -1;15090 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02687 P000.0000;05599 P000.0029;07668 P000.0026;09695 P000.0036;10560 P000.0028;07766 P000.0003;10590 P000.0004;12938 P000.0007;13743 P000.0008;09845 P000.0019;13080 P000.0039;13586 P000.0023;13959 P000.0024;11100 P000.0011;13912 P000.0012;14809 P000.0015;15090 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows07072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07088

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-165259) 33554432, degreeTerms% "02678 1;02692 -1;05570 -1;09664 -1;07668 -1;10590 -1;09920 -1;13490 -1;13080 -1;13912 -1;07817 -1;12904 -1;10560 -1;13743 -1;11190 -1;14852 -1;13959 -1;15090 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02692 P000.0000;05570 P000.0025;07668 P000.0026;07817 P000.0027;10560 P000.0028;09664 P000.0002;10590 P000.0004;12904 P000.0006;13743 P000.0008;09920 P000.0018;13080 P000.0039;11190 P000.0022;13959 P000.0024;13490 P000.0010;13912 P000.0012;14852 P000.0014;15090 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (133581) 67108864, degreeTerms% "02678 1;02679 -1;08264 -1;10292 -1;09845 -1;11100 -1;09920 -1;13490 -1;13080 -1;13912 -1;10394 -1;14674 -1;13586 -1;14809 -1;11190 -1;14852 -1;13959 -1;15090 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02679 P000.0000;08264 P000.0042;09920 P000.0018;09845 P000.0019;13080 P000.0039;10394 P000.0040;11190 P000.0022;13586 P000.0023;13959 P000.0024;10292 P000.0009;13490 P000.0010;11100 P000.0011;13912 P000.0012;14674 P000.0041;14852 P000.0014;14809 P000.0015;15090 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02678 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (717977) 33554432, degreeTerms% "02678 1;02683 -1;06391 -1;12562 -1;09695 -1;12938 -1;07817 -1;12904 -1;10560 -1;13743 -1;10394 -1;14674 -1;13586 -1;14809 -1;11190 -1;14852 -1;13959 -1;15090 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02683 P000.0000;06391 P000.0032;07817 P000.0027;09695 P000.0036;10560 P000.0028;12562 P000.0005;12904 P000.0006;12938 P000.0007;13743 P000.0008;10394 P000.0040;11190 P000.0022;13586 P000.0023;13959 P000.0024;14674 P000.0041;14852 P000.0014;14809 P000.0015;15090 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-709943) 16777216, degreeTerms% "06235 1;06241 -1;16554 -1;17325 -1;18640 -1;19611 -1;18712 -1;19730 -1;22960 -1;23334 -1;22196 -1;24330 -1;25873 -1;26846 -1;26294 -1;27067 -1;30537 -1;31037 -1;25167 -1;25376 -1;28326 -1;29018 -1;28546 -1;29218 -1;31425 -1;31789 -1;32171 -1;32660 -1;33134 -1;33281 -1;33349 -1;33494 -1;33638 -1;33807 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06241 R004.1464;16554 R004.1465;17325 R004.1466;18640 R004.1467;19611 R004.1468;18712 R004.1469;19730 R004.1470;22960 R004.1471;23334 R004.1472;22196 R004.1473;24330 R004.1474;25873 R004.1475;26846 R004.1476;26294 R004.1477;27067 R004.1478;30537 R004.1479;31037 R004.1480;25167 R004.1481;25376 R004.1482;28326 R004.1483;29018 R004.1484;28546 R004.1485;29218 R004.1486;31425 R004.1487;31789 R004.1488;32171 R004.1489;32660 R004.1490;33134 R004.1491;33281 R004.1492;33349 R004.1493;33494 R004.1494;33638 R004.1495;33807 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2835049) 67108864, degreeTerms% "06235 1;06240 -1;16944 -1;17325 -1;19439 -1;19611 -1;19508 -1;19730 -1;23245 -1;23334 -1;24218 -1;24330 -1;26603 -1;26846 -1;26987 -1;27067 -1;30980 -1;31037 -1;24905 -1;25376 -1;27834 -1;29018 -1;29086 -1;29218 -1;31735 -1;31789 -1;32594 -1;32660 -1;33203 -1;33281 -1;33416 -1;33494 -1;33716 -1;33807 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06240 R004.1464;16944 R004.1497;17325 R004.1466;19439 R004.1498;19611 R004.1468;19508 R004.1499;19730 R004.1470;23245 R004.1500;23334 R004.1472;24218 R004.1501;24330 R004.1474;26603 R004.1502;26846 R004.1476;26987 R004.1503;27067 R004.1478;30980 R004.1504;31037 R004.1480;24905 R004.1505;25376 R004.1482;27834 R004.1506;29018 R004.1484;29086 R004.1507;29218 R004.1486;31735 R004.1508;31789 R004.1488;32594 R004.1509;32660 R004.1490;33203 R004.1510;33281 R004.1492;33416 R004.1511;33494 R004.1494;33716 R004.1512;33807 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6446837) 67108864, degreeTerms% "06235 1;06239 -1;18026 -1;18640 -1;19439 -1;19611 -1;22713 -1;22960 -1;23245 -1;23334 -1;24764 -1;25873 -1;26603 -1;26846 -1;30489 -1;30537 -1;30980 -1;31037 -1;27478 -1;28326 -1;27834 -1;29018 -1;31379 -1;31425 -1;31735 -1;31789 -1;33092 -1;33134 -1;33203 -1;33281 -1;33560 -1;33638 -1;33716 -1;33807 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06239 R004.1464;18026 R004.1513;18640 R004.1467;19439 R004.1498;19611 R004.1468;22713 R004.1514;22960 R004.1471;23245 R004.1500;23334 R004.1472;24764 R004.1515;25873 R004.1475;26603 R004.1502;26846 R004.1476;30489 R004.1516;30537 R004.1479;30980 R004.1504;31037 R004.1480;27478 R004.1517;28326 R004.1483;27834 R004.1506;29018 R004.1484;31379 R004.1518;31425 R004.1487;31735 R004.1508;31789 R004.1488;33092 R004.1519;33134 R004.1491;33203 R004.1510;33281 R004.1492;33560 R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-729367) 8388608, degreeTerms% "06235 1;06238 -1;18434 -1;18712 -1;19508 -1;19730 -1;22713 -1;22960 -1;23245 -1;23334 -1;26072 -1;26294 -1;26987 -1;27067 -1;30489 -1;30537 -1;30980 -1;31037 -1;28436 -1;28546 -1;29086 -1;29218 -1;31379 -1;31425 -1;31735 -1;31789 -1;33311 -1;33349 -1;33416 -1;33494 -1;33560 -1;33638 -1;33716 -1;33807 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06238 R004.1464;18434 R004.1521;18712 R004.1469;19508 R004.1499;19730 R004.1470;22713 R004.1514;22960 R004.1471;23245 R004.1500;23334 R004.1472;26072 R004.1522;26294 R004.1477;26987 R004.1503;27067 R004.1478;30489 R004.1516;30537 R004.1479;30980 R004.1504;31037 R004.1480;28436 R004.1523;28546 R004.1485;29086 R004.1507;29218 R004.1486;31379 R004.1518;31425 R004.1487;31735 R004.1508;31789 R004.1488;33311 R004.1524;33349 R004.1493;33416 R004.1511;33494 R004.1494;33560 R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4130929) 33554432, degreeTerms% "06235 1;06237 -1;21811 -1;22196 -1;24218 -1;24330 -1;24764 -1;25873 -1;26603 -1;26846 -1;26072 -1;26294 -1;26987 -1;27067 -1;30489 -1;30537 -1;30980 -1;31037 -1;32134 -1;32171 -1;32594 -1;32660 -1;33092 -1;33134 -1;33203 -1;33281 -1;33311 -1;33349 -1;33416 -1;33494 -1;33560 -1;33638 -1;33716 -1;33807 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06237 R004.1464;21811 R004.1525;22196 R004.1473;24218 R004.1501;24330 R004.1474;24764 R004.1515;25873 R004.1475;26603 R004.1502;26846 R004.1476;26072 R004.1522;26294 R004.1477;26987 R004.1503;27067 R004.1478;30489 R004.1516;30537 R004.1479;30980 R004.1504;31037 R004.1480;32134 R004.1526;32171 R004.1489;32594 R004.1509;32660 R004.1490;33092 R004.1519;33134 R004.1491;33203 R004.1510;33281 R004.1492;33311 R004.1524;33349 R004.1493;33416 R004.1511;33494 R004.1494;33560 R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06235 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2275765) 33554432, degreeTerms% "06235 1;06236 -1;24686 -1;25167 -1;24905 -1;25376 -1;27478 -1;28326 -1;27834 -1;29018 -1;28436 -1;28546 -1;29086 -1;29218 -1;31379 -1;31425 -1;31735 -1;31789 -1;32134 -1;32171 -1;32594 -1;32660 -1;33092 -1;33134 -1;33203 -1;33281 -1;33311 -1;33349 -1;33416 -1;33494 -1;33560 -1;33638 -1;33716 -1;33807 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06236 R004.1464;24686 R004.1527;25167 R004.1481;24905 R004.1505;25376 R004.1482;27478 R004.1517;28326 R004.1483;27834 R004.1506;29018 R004.1484;28436 R004.1523;28546 R004.1485;29086 R004.1507;29218 R004.1486;31379 R004.1518;31425 R004.1487;31735 R004.1508;31789 R004.1488;32134 R004.1526;32171 R004.1489;32594 R004.1509;32660 R004.1490;33092 R004.1519;33134 R004.1491;33203 R004.1510;33281 R004.1492;33311 R004.1524;33349 R004.1493;33416 R004.1511;33494 R004.1494;33560 R004.1520;33638 R004.1495;33716 R004.1512;33807 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1656801) 33554432, degreeTerms% "02665 1;02667 -1;06248 -1;07799 -1;09657 -1;10548 -1;10306 -1;11181 -1;13497 -1;13944 -1;12558 -1;12898 -1;12897 -1;13738 -1;14682 -1;14841 -1;14838 -1;15085 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02667 P000.0000;06248 P000.0001;09657 P000.0002;07799 P000.0003;10548 P000.0004;12558 P000.0005;12897 P000.0006;12898 P000.0007;13738 P000.0008;10306 P000.0009;13497 P000.0010;11181 P000.0011;13944 P000.0012;14682 P000.0033;14838 P000.0014;14841 P000.0015;15085 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1385559) 67108864, degreeTerms% "02665 1;02671 -1;05564 -1;07799 -1;07663 -1;10548 -1;09936 -1;11181 -1;13112 -1;13944 -1;09655 -1;12898 -1;10546 -1;13738 -1;13492 -1;14841 -1;13940 -1;15085 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02671 P000.0000;05564 P000.0029;07663 P000.0026;09655 P000.0036;10546 P000.0028;07799 P000.0003;10548 P000.0004;12898 P000.0007;13738 P000.0008;09936 P000.0019;13112 P000.0020;13492 P000.0037;13940 P000.0024;11181 P000.0011;13944 P000.0012;14841 P000.0015;15085 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-21827) 67108864, degreeTerms% "02665 1;02672 -1;05563 -1;09657 -1;07663 -1;10548 -1;09934 -1;13497 -1;13112 -1;13944 -1;07796 -1;12897 -1;10546 -1;13738 -1;11177 -1;14838 -1;13940 -1;15085 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02672 P000.0035;05563 P000.0025;07663 P000.0026;07796 P000.0027;10546 P000.0028;09657 P000.0002;10548 P000.0004;12897 P000.0006;13738 P000.0008;09934 P000.0018;13112 P000.0020;11177 P000.0022;13940 P000.0024;13497 P000.0010;13944 P000.0012;14838 P000.0014;15085 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-672159) 33554432, degreeTerms% "02665 1;02666 -1;08322 -1;10306 -1;09936 -1;11181 -1;09934 -1;13497 -1;13112 -1;13944 -1;10301 -1;14682 -1;13492 -1;14841 -1;11177 -1;14838 -1;13940 -1;15085 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02666 P000.0000;08322 P000.0017;09934 P000.0018;09936 P000.0019;13112 P000.0020;10301 P000.0021;11177 P000.0022;13492 P000.0037;13940 P000.0024;10306 P000.0009;13497 P000.0010;11181 P000.0011;13944 P000.0012;14682 P000.0033;14838 P000.0014;14841 P000.0015;15085 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02665 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-758669) 33554432, degreeTerms% "02665 1;02668 -1;06244 -1;12558 -1;09655 -1;12898 -1;07796 -1;12897 -1;10546 -1;13738 -1;10301 -1;14682 -1;13492 -1;14841 -1;11177 -1;14838 -1;13940 -1;15085 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02668 P000.0000;06244 P000.0032;07796 P000.0027;09655 P000.0036;10546 P000.0028;12558 P000.0005;12897 P000.0006;12898 P000.0007;13738 P000.0008;10301 P000.0021;11177 P000.0022;13492 P000.0037;13940 P000.0024;14682 P000.0033;14838 P000.0014;14841 P000.0015;15085 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4431721) 67108864, degreeTerms% "06242 1;06248 -1;16555 -1;17326 -1;18641 -1;19612 -1;18714 -1;19733 -1;22961 -1;23335 -1;22193 -1;24329 -1;25872 -1;26845 -1;26295 -1;27069 -1;30538 -1;31038 -1;25168 -1;25377 -1;28327 -1;29019 -1;28548 -1;29220 -1;31426 -1;31790 -1;32172 -1;32661 -1;33135 -1;33282 -1;33351 -1;33495 -1;33639 -1;33808 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06248 R004.1464;16555 R004.1465;17326 R004.1466;18641 R004.1467;19612 R004.1468;18714 R004.1469;19733 R004.1470;22961 R004.1471;23335 R004.1472;22193 R004.1473;24329 R004.1474;25872 R004.1475;26845 R004.1476;26295 R004.1477;27069 R004.1478;30538 R004.1479;31038 R004.1480;25168 R004.1481;25377 R004.1482;28327 R004.1483;29019 R004.1484;28548 R004.1485;29220 R004.1486;31426 R004.1487;31790 R004.1488;32172 R004.1489;32661 R004.1490;33135 R004.1491;33282 R004.1492;33351 R004.1493;33495 R004.1494;33639 R004.1495;33808 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3500413) 33554432, degreeTerms% "06242 1;06247 -1;16950 -1;17326 -1;19440 -1;19612 -1;19511 -1;19733 -1;23246 -1;23335 -1;24216 -1;24329 -1;26602 -1;26845 -1;26989 -1;27069 -1;30981 -1;31038 -1;24911 -1;25377 -1;27841 -1;29019 -1;29088 -1;29220 -1;31736 -1;31790 -1;32595 -1;32661 -1;33204 -1;33282 -1;33417 -1;33495 -1;33717 -1;33808 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06247 R004.1464;16950 R004.1497;17326 R004.1466;19440 R004.1498;19612 R004.1468;19511 R004.1499;19733 R004.1470;23246 R004.1500;23335 R004.1472;24216 R004.1501;24329 R004.1474;26602 R004.1502;26845 R004.1476;26989 R004.1503;27069 R004.1478;30981 R004.1504;31038 R004.1480;24911 R004.1505;25377 R004.1482;27841 R004.1506;29019 R004.1484;29088 R004.1507;29220 R004.1486;31736 R004.1508;31790 R004.1488;32595 R004.1509;32661 R004.1490;33204 R004.1510;33282 R004.1492;33417 R004.1511;33495 R004.1494;33717 R004.1512;33808 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows07088
end
