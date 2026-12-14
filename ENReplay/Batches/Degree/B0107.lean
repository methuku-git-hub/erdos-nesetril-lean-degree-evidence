module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P026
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
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import ENReplay.Keys.P010

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-332413) 67108864, degreeTerms% "02468 1;02470 -1;06186 -1;09650 -1;07353 -1;10096 -1;12357 -1;12859 -1;12463 -1;13174 -1;09701 -1;12925 -1;10173 -1;13284 -1;12942 -1;14523 -1;13301 -1;14584 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02470 P003.1098;06186 P003.1099;07353 P003.1076;09650 P003.1091;10096 P003.1077;12357 P003.1100;12463 P003.1080;12859 P003.1093;13174 P003.1081;09701 P003.1101;10173 P003.1084;12925 P003.1095;13284 P003.1085;12942 P003.1102;13301 P003.1088;14523 P003.1097;14584 P003.1089"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-332413) 67108864, degreeTerms% "02468 1;02470 -1;06186 -1;09650 -1;07353 -1;10096 -1;12357 -1;12859 -1;12463 -1;13174 -1;09701 -1;12925 -1;10173 -1;13284 -1;12942 -1;14523 -1;13301 -1;14584 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02468 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-321521) 67108864, degreeTerms% "02468 1;02469 -1;06127 -1;12393 -1;07369 -1;12490 -1;09701 -2;12925 -2;10173 -2;13284 -2;12942 -1;14523 -1;13301 -1;14584 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02469 P003.1073;06127 P003.1103;07369 P003.1082;12393 P003.1094;12490 P003.1083;09701 P003.1101;10173 P003.1084;12925 P003.1095;13284 P003.1085;09701 P003.1104;10173 P003.1086;12925 P003.1096;13284 P003.1087;12942 P003.1102;13301 P003.1088;14523 P003.1097;14584 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1771651) 67108864, degreeTerms% "06075 1;06080 -1;16528 -1;17297 -1;18635 -2;19552 -2;22918 -1;23282 -1;22109 -1;24294 -1;25867 -2;26775 -2;30458 -1;30941 -1;25140 -1;25198 -1;28284 -2;28374 -2;31352 -1;31701 -1;32092 -1;32560 -1;32681 -2;32825 -2;32937 -1;33064 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06080 R004.1383;16528 R004.1384;17297 R004.1385;18635 R004.1386;19552 R004.1387;18635 R004.1388;19552 R004.1389;22918 R004.1390;23282 R004.1391;22109 R004.1392;24294 R004.1393;25867 R004.1394;26775 R004.1395;25867 R004.1396;26775 R004.1397;30458 R004.1398;30941 R004.1399;25140 R004.1400;25198 R004.1401;28284 R004.1402;28374 R004.1403;28284 R004.1404;28374 R004.1405;31352 R004.1406;31701 R004.1407;32092 R004.1408;32560 R004.1409;32681 R004.1410;32825 R004.1411;32681 R004.1412;32825 R004.1413;32937 R004.1414;33064 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (371) 524288, degreeTerms% "06075 1;06079 -1;16748 -1;17297 -1;19405 -2;19552 -2;23218 -1;23282 -1;24176 -1;24294 -1;26543 -2;26775 -2;30892 -1;30941 -1;24567 -1;25198 -1;27561 -2;28374 -2;31652 -1;31701 -1;32525 -1;32560 -1;32747 -2;32825 -2;32995 -1;33064 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06079 R004.1383;16748 R004.1416;17297 R004.1385;19405 R004.1417;19552 R004.1387;19405 R004.1418;19552 R004.1389;23218 R004.1419;23282 R004.1391;24176 R004.1420;24294 R004.1393;26543 R004.1421;26775 R004.1395;26543 R004.1422;26775 R004.1397;30892 R004.1423;30941 R004.1399;24567 R004.1424;25198 R004.1401;27561 R004.1425;28374 R004.1403;27561 R004.1426;28374 R004.1405;31652 R004.1427;31701 R004.1407;32525 R004.1428;32560 R004.1409;32747 R004.1429;32825 R004.1411;32747 R004.1430;32825 R004.1413;32995 R004.1431;33064 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-590687) 67108864, degreeTerms% "06075 1;06078 -1;18387 -1;18635 -1;19405 -1;19552 -1;22679 -1;22918 -1;23218 -1;23282 -1;25739 -1;25867 -1;26543 -1;26775 -1;30418 -1;30458 -1;30892 -1;30941 -1;27424 -1;28284 -1;27561 -1;28374 -1;31312 -1;31352 -1;31652 -1;31701 -1;32615 -1;32681 -1;32747 -1;32825 -1;32879 -1;32937 -1;32995 -1;33064 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06078 R004.1432;18387 R004.1433;18635 R004.1386;19405 R004.1417;19552 R004.1387;22679 R004.1434;22918 R004.1390;23218 R004.1419;23282 R004.1391;25739 R004.1435;25867 R004.1394;26543 R004.1421;26775 R004.1395;30418 R004.1436;30458 R004.1398;30892 R004.1423;30941 R004.1399;27424 R004.1437;28284 R004.1402;27561 R004.1425;28374 R004.1403;31312 R004.1438;31352 R004.1406;31652 R004.1427;31701 R004.1407;32615 R004.1439;32681 R004.1410;32747 R004.1429;32825 R004.1411;32879 R004.1440;32937 R004.1414;32995 R004.1431;33064 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-590687) 67108864, degreeTerms% "06075 1;06078 -1;18387 -1;18635 -1;19405 -1;19552 -1;22679 -1;22918 -1;23218 -1;23282 -1;25739 -1;25867 -1;26543 -1;26775 -1;30418 -1;30458 -1;30892 -1;30941 -1;27424 -1;28284 -1;27561 -1;28374 -1;31312 -1;31352 -1;31652 -1;31701 -1;32615 -1;32681 -1;32747 -1;32825 -1;32879 -1;32937 -1;32995 -1;33064 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-546343) 67108864, degreeTerms% "06075 1;06077 -1;21767 -1;22109 -1;24176 -1;24294 -1;25739 -2;25867 -2;26543 -2;26775 -2;30418 -1;30458 -1;30892 -1;30941 -1;32058 -1;32092 -1;32525 -1;32560 -1;32615 -2;32681 -2;32747 -2;32825 -2;32879 -1;32937 -1;32995 -1;33064 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06077 R004.1383;21767 R004.1441;22109 R004.1392;24176 R004.1420;24294 R004.1393;25739 R004.1435;25867 R004.1394;26543 R004.1421;26775 R004.1395;25739 R004.1442;25867 R004.1396;26543 R004.1422;26775 R004.1397;30418 R004.1436;30458 R004.1398;30892 R004.1423;30941 R004.1399;32058 R004.1443;32092 R004.1408;32525 R004.1428;32560 R004.1409;32615 R004.1439;32681 R004.1410;32747 R004.1429;32825 R004.1411;32615 R004.1444;32681 R004.1412;32747 R004.1430;32825 R004.1413;32879 R004.1440;32937 R004.1414;32995 R004.1431;33064 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06075 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1936235) 67108864, degreeTerms% "06075 1;06076 -1;24162 -1;25140 -1;24567 -1;25198 -1;27424 -2;28284 -2;27561 -2;28374 -2;31312 -1;31352 -1;31652 -1;31701 -1;32058 -1;32092 -1;32525 -1;32560 -1;32615 -2;32681 -2;32747 -2;32825 -2;32879 -1;32937 -1;32995 -1;33064 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06076 R004.1383;24162 R004.1445;25140 R004.1400;24567 R004.1424;25198 R004.1401;27424 R004.1437;28284 R004.1402;27561 R004.1425;28374 R004.1403;27424 R004.1446;28284 R004.1404;27561 R004.1426;28374 R004.1405;31312 R004.1438;31352 R004.1406;31652 R004.1427;31701 R004.1407;32058 R004.1443;32092 R004.1408;32525 R004.1428;32560 R004.1409;32615 R004.1439;32681 R004.1410;32747 R004.1429;32825 R004.1411;32615 R004.1444;32681 R004.1412;32747 R004.1430;32825 R004.1413;32879 R004.1440;32937 R004.1414;32995 R004.1431;33064 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2273291) 67108864, degreeTerms% "06081 1;06086 -1;16529 -1;17298 -1;18636 -2;19553 -2;22919 -1;23283 -1;22118 -1;24295 -1;25868 -2;26776 -2;30459 -1;30942 -1;25139 -1;25197 -1;28283 -2;28373 -2;31351 -1;31700 -1;32093 -1;32561 -1;32682 -2;32826 -2;32938 -1;33065 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06086 R004.1383;16529 R004.1384;17298 R004.1385;18636 R004.1386;19553 R004.1387;18636 R004.1388;19553 R004.1389;22919 R004.1390;23283 R004.1391;22118 R004.1392;24295 R004.1393;25868 R004.1394;26776 R004.1395;25868 R004.1396;26776 R004.1397;30459 R004.1398;30942 R004.1399;25139 R004.1400;25197 R004.1401;28283 R004.1402;28373 R004.1403;28283 R004.1404;28373 R004.1405;31351 R004.1406;31700 R004.1407;32093 R004.1408;32561 R004.1409;32682 R004.1410;32826 R004.1411;32682 R004.1412;32826 R004.1413;32938 R004.1414;33065 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-722665) 33554432, degreeTerms% "06081 1;06085 -1;16749 -1;17298 -1;19406 -2;19553 -2;23219 -1;23283 -1;24177 -1;24295 -1;26544 -2;26776 -2;30893 -1;30942 -1;24566 -1;25197 -1;27560 -2;28373 -2;31651 -1;31700 -1;32526 -1;32561 -1;32748 -2;32826 -2;32996 -1;33065 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06085 R004.1383;16749 R004.1416;17298 R004.1385;19406 R004.1417;19553 R004.1387;19406 R004.1418;19553 R004.1389;23219 R004.1419;23283 R004.1391;24177 R004.1420;24295 R004.1393;26544 R004.1421;26776 R004.1395;26544 R004.1422;26776 R004.1397;30893 R004.1423;30942 R004.1399;24566 R004.1424;25197 R004.1401;27560 R004.1425;28373 R004.1403;27560 R004.1426;28373 R004.1405;31651 R004.1427;31700 R004.1407;32526 R004.1428;32561 R004.1409;32748 R004.1429;32826 R004.1411;32748 R004.1430;32826 R004.1413;32996 R004.1431;33065 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (177901) 67108864, degreeTerms% "06081 1;06084 -1;18388 -1;18636 -1;19406 -1;19553 -1;22680 -1;22919 -1;23219 -1;23283 -1;25740 -1;25868 -1;26544 -1;26776 -1;30419 -1;30459 -1;30893 -1;30942 -1;27423 -1;28283 -1;27560 -1;28373 -1;31311 -1;31351 -1;31651 -1;31700 -1;32616 -1;32682 -1;32748 -1;32826 -1;32880 -1;32938 -1;32996 -1;33065 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06084 R004.1432;18388 R004.1433;18636 R004.1386;19406 R004.1417;19553 R004.1387;22680 R004.1434;22919 R004.1390;23219 R004.1419;23283 R004.1391;25740 R004.1435;25868 R004.1394;26544 R004.1421;26776 R004.1395;30419 R004.1436;30459 R004.1398;30893 R004.1423;30942 R004.1399;27423 R004.1437;28283 R004.1402;27560 R004.1425;28373 R004.1403;31311 R004.1438;31351 R004.1406;31651 R004.1427;31700 R004.1407;32616 R004.1439;32682 R004.1410;32748 R004.1429;32826 R004.1411;32880 R004.1440;32938 R004.1414;32996 R004.1431;33065 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (177901) 67108864, degreeTerms% "06081 1;06084 -1;18388 -1;18636 -1;19406 -1;19553 -1;22680 -1;22919 -1;23219 -1;23283 -1;25740 -1;25868 -1;26544 -1;26776 -1;30419 -1;30459 -1;30893 -1;30942 -1;27423 -1;28283 -1;27560 -1;28373 -1;31311 -1;31351 -1;31651 -1;31700 -1;32616 -1;32682 -1;32748 -1;32826 -1;32880 -1;32938 -1;32996 -1;33065 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-287335) 67108864, degreeTerms% "06081 1;06083 -1;21772 -1;22118 -1;24177 -1;24295 -1;25740 -2;25868 -2;26544 -2;26776 -2;30419 -1;30459 -1;30893 -1;30942 -1;32059 -1;32093 -1;32526 -1;32561 -1;32616 -2;32682 -2;32748 -2;32826 -2;32880 -1;32938 -1;32996 -1;33065 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06083 R004.1383;21772 R004.1441;22118 R004.1392;24177 R004.1420;24295 R004.1393;25740 R004.1435;25868 R004.1394;26544 R004.1421;26776 R004.1395;25740 R004.1442;25868 R004.1396;26544 R004.1422;26776 R004.1397;30419 R004.1436;30459 R004.1398;30893 R004.1423;30942 R004.1399;32059 R004.1443;32093 R004.1408;32526 R004.1428;32561 R004.1409;32616 R004.1439;32682 R004.1410;32748 R004.1429;32826 R004.1411;32616 R004.1444;32682 R004.1412;32748 R004.1430;32826 R004.1413;32880 R004.1440;32938 R004.1414;32996 R004.1431;33065 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06081 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (163929) 33554432, degreeTerms% "06081 1;06082 -1;24148 -1;25139 -1;24566 -1;25197 -1;27423 -2;28283 -2;27560 -2;28373 -2;31311 -1;31351 -1;31651 -1;31700 -1;32059 -1;32093 -1;32526 -1;32561 -1;32616 -2;32682 -2;32748 -2;32826 -2;32880 -1;32938 -1;32996 -1;33065 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06082 R004.1383;24148 R004.1445;25139 R004.1400;24566 R004.1424;25197 R004.1401;27423 R004.1437;28283 R004.1402;27560 R004.1425;28373 R004.1403;27423 R004.1446;28283 R004.1404;27560 R004.1426;28373 R004.1405;31311 R004.1438;31351 R004.1406;31651 R004.1427;31700 R004.1407;32059 R004.1443;32093 R004.1408;32526 R004.1428;32561 R004.1409;32616 R004.1439;32682 R004.1410;32748 R004.1429;32826 R004.1411;32616 R004.1444;32682 R004.1412;32748 R004.1430;32826 R004.1413;32880 R004.1440;32938 R004.1414;32996 R004.1431;33065 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-425113) 67108864, degreeTerms% "02440 1;02443 -1;06093 -1;07306 -1;09622 -1;10061 -1;09629 -1;10075 -1;12841 -1;13156 -1;12345 -1;12453 -1;12839 -1;13154 -1;12890 -1;13249 -1;14499 -1;14560 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02443 P003.1073;06093 P003.1099;07306 P003.1076;09622 P003.1091;10061 P003.1077;12345 P003.1100;12453 P003.1080;12839 P003.1093;13154 P003.1081;09629 P003.1101;10075 P003.1084;12841 P003.1095;13156 P003.1085;12890 P003.1102;13249 P003.1088;14499 P003.1097;14560 P003.1089"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06864

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-818217) 67108864, degreeTerms% "02440 1;02447 -1;04861 -1;07306 -1;07305 -1;10061 -1;07340 -1;10075 -1;12454 -1;13156 -1;07338 -1;12453 -1;10072 -1;13154 -1;10146 -1;13249 -1;13247 -1;14560 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02447 P003.1073;04861 P003.1074;07305 P003.1075;07306 P003.1076;10061 P003.1077;07338 P003.1078;10072 P003.1079;12453 P003.1080;13154 P003.1081;07340 P003.1082;12454 P003.1083;10075 P003.1084;13156 P003.1085;10146 P003.1086;13247 P003.1087;13249 P003.1088;14560 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1045613) 67108864, degreeTerms% "02440 1;02444 -1;06091 -1;09622 -1;07305 -1;10061 -1;12346 -1;12841 -1;12454 -1;13156 -1;09626 -1;12839 -1;10072 -1;13154 -1;12888 -1;14499 -1;13247 -1;14560 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02444 P003.1073;06091 P003.1090;07305 P003.1075;09622 P003.1091;10061 P003.1077;09626 P003.1092;10072 P003.1079;12839 P003.1093;13154 P003.1081;12346 P003.1094;12454 P003.1083;12841 P003.1095;13156 P003.1085;12888 P003.1096;13247 P003.1087;14499 P003.1097;14560 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1076645) 67108864, degreeTerms% "02440 1;02441 -1;06179 -1;09629 -1;07340 -1;10075 -1;12346 -1;12841 -1;12454 -1;13156 -1;09674 -1;12890 -1;10146 -1;13249 -1;12888 -1;14499 -1;13247 -1;14560 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02441 P003.1073;06179 P003.1103;07340 P003.1082;12346 P003.1094;12454 P003.1083;09629 P003.1101;10075 P003.1084;12841 P003.1095;13156 P003.1085;09674 P003.1104;10146 P003.1086;12888 P003.1096;13247 P003.1087;12890 P003.1102;13249 P003.1088;14499 P003.1097;14560 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02440 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-263075) 33554432, degreeTerms% "02440 1;02442 -1;06177 -1;12345 -1;07338 -1;12453 -1;09626 -1;12839 -1;10072 -1;13154 -1;09674 -1;12890 -1;10146 -1;13249 -1;12888 -1;14499 -1;13247 -1;14560 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02442 P003.1073;06177 P003.1106;07338 P003.1078;09626 P003.1092;10072 P003.1079;12345 P003.1100;12453 P003.1080;12839 P003.1093;13154 P003.1081;09674 P003.1104;10146 P003.1086;12888 P003.1096;13247 P003.1087;12890 P003.1102;13249 P003.1088;14499 P003.1097;14560 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1301857) 67108864, degreeTerms% "06087 1;06093 -1;16530 -1;17299 -1;18637 -1;19554 -1;18638 -1;19556 -1;22920 -1;23285 -1;22121 -1;24296 -1;25869 -1;26777 -1;25871 -1;26780 -1;30460 -1;30944 -1;25139 -1;25193 -1;28282 -1;28368 -1;28283 -1;28370 -1;31353 -1;31703 -1;32096 -1;32565 -1;32683 -1;32827 -1;32684 -1;32828 -1;32939 -1;33066 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06093 R004.1383;16530 R004.1384;17299 R004.1385;18637 R004.1386;19554 R004.1387;18638 R004.1388;19556 R004.1389;22920 R004.1390;23285 R004.1391;22121 R004.1392;24296 R004.1393;25869 R004.1394;26777 R004.1395;25871 R004.1396;26780 R004.1397;30460 R004.1398;30944 R004.1399;25139 R004.1447;25193 R004.1401;28282 R004.1448;28368 R004.1403;28283 R004.1449;28370 R004.1405;31353 R004.1406;31703 R004.1407;32096 R004.1408;32565 R004.1409;32683 R004.1410;32827 R004.1411;32684 R004.1412;32828 R004.1413;32939 R004.1414;33066 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (234439) 67108864, degreeTerms% "06087 1;06092 -1;16745 -1;17299 -1;19407 -1;19554 -1;19408 -1;19556 -1;23220 -1;23285 -1;24179 -1;24296 -1;26545 -1;26777 -1;26548 -1;26780 -1;30895 -1;30944 -1;24563 -1;25193 -1;27556 -1;28368 -1;27558 -1;28370 -1;31654 -1;31703 -1;32530 -1;32565 -1;32749 -1;32827 -1;32750 -1;32828 -1;32997 -1;33066 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06092 R004.1383;16745 R004.1416;17299 R004.1385;19407 R004.1417;19554 R004.1387;19408 R004.1418;19556 R004.1389;23220 R004.1419;23285 R004.1391;24179 R004.1420;24296 R004.1393;26545 R004.1421;26777 R004.1395;26548 R004.1422;26780 R004.1397;30895 R004.1423;30944 R004.1399;24563 R004.1424;25193 R004.1401;27556 R004.1425;28368 R004.1403;27558 R004.1426;28370 R004.1405;31654 R004.1427;31703 R004.1407;32530 R004.1428;32565 R004.1409;32749 R004.1429;32827 R004.1411;32750 R004.1430;32828 R004.1413;32997 R004.1431;33066 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-136101) 16777216, degreeTerms% "06087 1;06091 -1;18389 -1;18637 -1;19407 -1;19554 -1;22681 -1;22920 -1;23220 -1;23285 -1;25741 -1;25869 -1;26545 -1;26777 -1;30420 -1;30460 -1;30895 -1;30944 -1;27420 -1;28282 -1;27556 -1;28368 -1;31313 -1;31353 -1;31654 -1;31703 -1;32617 -1;32683 -1;32749 -1;32827 -1;32881 -1;32939 -1;32997 -1;33066 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06091 R004.1383;18389 R004.1433;18637 R004.1386;19407 R004.1417;19554 R004.1387;22681 R004.1434;22920 R004.1390;23220 R004.1419;23285 R004.1391;25741 R004.1435;25869 R004.1394;26545 R004.1421;26777 R004.1395;30420 R004.1436;30460 R004.1398;30895 R004.1423;30944 R004.1399;27420 R004.1437;28282 R004.1448;27556 R004.1425;28368 R004.1403;31313 R004.1438;31353 R004.1406;31654 R004.1427;31703 R004.1407;32617 R004.1439;32683 R004.1410;32749 R004.1429;32827 R004.1411;32881 R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-433435) 67108864, degreeTerms% "06087 1;06090 -1;18392 -1;18638 -1;19408 -1;19556 -1;22681 -1;22920 -1;23220 -1;23285 -1;25745 -1;25871 -1;26548 -1;26780 -1;30420 -1;30460 -1;30895 -1;30944 -1;27421 -1;28283 -1;27558 -1;28370 -1;31313 -1;31353 -1;31654 -1;31703 -1;32618 -1;32684 -1;32750 -1;32828 -1;32881 -1;32939 -1;32997 -1;33066 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06090 R004.1383;18392 R004.1450;18638 R004.1388;19408 R004.1418;19556 R004.1389;22681 R004.1434;22920 R004.1390;23220 R004.1419;23285 R004.1391;25745 R004.1442;25871 R004.1396;26548 R004.1422;26780 R004.1397;30420 R004.1436;30460 R004.1398;30895 R004.1423;30944 R004.1399;27421 R004.1446;28283 R004.1449;27558 R004.1426;28370 R004.1405;31313 R004.1438;31353 R004.1406;31654 R004.1427;31703 R004.1407;32618 R004.1444;32684 R004.1412;32750 R004.1430;32828 R004.1413;32881 R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-203517) 33554432, degreeTerms% "06087 1;06089 -1;21775 -1;22121 -1;24179 -1;24296 -1;25741 -1;25869 -1;26545 -1;26777 -1;25745 -1;25871 -1;26548 -1;26780 -1;30420 -1;30460 -1;30895 -1;30944 -1;32062 -1;32096 -1;32530 -1;32565 -1;32617 -1;32683 -1;32749 -1;32827 -1;32618 -1;32684 -1;32750 -1;32828 -1;32881 -1;32939 -1;32997 -1;33066 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06089 R004.1383;21775 R004.1441;22121 R004.1392;24179 R004.1420;24296 R004.1393;25741 R004.1435;25869 R004.1394;26545 R004.1421;26777 R004.1395;25745 R004.1442;25871 R004.1396;26548 R004.1422;26780 R004.1397;30420 R004.1436;30460 R004.1398;30895 R004.1423;30944 R004.1399;32062 R004.1443;32096 R004.1408;32530 R004.1428;32565 R004.1409;32617 R004.1439;32683 R004.1410;32749 R004.1429;32827 R004.1411;32618 R004.1444;32684 R004.1412;32750 R004.1430;32828 R004.1413;32881 R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06087 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (343979) 67108864, degreeTerms% "06087 1;06088 -1;24160 -1;25139 -1;24563 -1;25193 -1;27420 -1;28282 -1;27556 -1;28368 -1;27421 -1;28283 -1;27558 -1;28370 -1;31313 -1;31353 -1;31654 -1;31703 -1;32062 -1;32096 -1;32530 -1;32565 -1;32617 -1;32683 -1;32749 -1;32827 -1;32618 -1;32684 -1;32750 -1;32828 -1;32881 -1;32939 -1;32997 -1;33066 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06088 R004.1383;24160 R004.1445;25139 R004.1447;24563 R004.1424;25193 R004.1401;27420 R004.1437;28282 R004.1448;27556 R004.1425;28368 R004.1403;27421 R004.1446;28283 R004.1449;27558 R004.1426;28370 R004.1405;31313 R004.1438;31353 R004.1406;31654 R004.1427;31703 R004.1407;32062 R004.1443;32096 R004.1408;32530 R004.1428;32565 R004.1409;32617 R004.1439;32683 R004.1410;32749 R004.1429;32827 R004.1411;32618 R004.1444;32684 R004.1412;32750 R004.1430;32828 R004.1413;32881 R004.1440;32939 R004.1414;32997 R004.1431;33066 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-430171) 67108864, degreeTerms% "02450 1;02451 -1;06099 -1;07312 -1;09636 -2;10082 -2;12847 -1;13162 -1;12381 -1;12479 -1;12883 -2;13242 -2;14503 -1;14564 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02451 P003.1073;06099 P003.1103;07312 P003.1082;12381 P003.1094;12479 P003.1083;09636 P003.1110;10082 P003.1107;12883 P003.1095;13242 P003.1085;09636 R004.1451;10082 P003.1108;12883 P003.1096;13242 P003.1087;12847 P003.1102;13162 P003.1088;14503 P003.1097;14564 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (187295) 33554432, degreeTerms% "02450 1;02458 -1;04865 -1;07312 -1;07333 -2;10082 -2;12457 -1;13162 -1;07310 -1;12479 -1;10078 -2;13242 -2;13159 -1;14564 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02458 P003.1073;04865 P003.1074;07310 P003.1075;07333 P003.1076;10078 P003.1077;07333 P003.1078;10078 P003.1079;12457 P003.1080;13159 P003.1081;07312 P003.1082;12479 P003.1083;10082 P003.1107;13242 P003.1085;10082 P003.1108;13242 P003.1087;13162 P003.1088;14564 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-162103) 67108864, degreeTerms% "02450 1;02453 -1;06172 -1;09636 -1;07333 -1;10082 -1;12349 -1;12847 -1;12457 -1;13162 -1;09632 -1;12883 -1;10078 -1;13242 -1;12844 -1;14503 -1;13159 -1;14564 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02453 P003.1098;06172 P003.1099;07333 P003.1076;09632 P003.1091;10078 P003.1077;12349 P003.1100;12457 P003.1080;12844 P003.1093;13159 P003.1081;09636 P003.1110;10082 P003.1107;12883 P003.1095;13242 P003.1085;12847 P003.1102;13162 P003.1088;14503 P003.1097;14564 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-162103) 67108864, degreeTerms% "02450 1;02453 -1;06172 -1;09636 -1;07333 -1;10082 -1;12349 -1;12847 -1;12457 -1;13162 -1;09632 -1;12883 -1;10078 -1;13242 -1;12844 -1;14503 -1;13159 -1;14564 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02450 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1626747) 67108864, degreeTerms% "02450 1;02456 -1;06096 -1;12381 -1;07310 -1;12479 -1;09632 -2;12883 -2;10078 -2;13242 -2;12844 -1;14503 -1;13159 -1;14564 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02456 P003.1073;06096 P003.1090;07310 P003.1075;09632 P003.1091;10078 P003.1077;09632 P003.1092;10078 P003.1079;12844 P003.1093;13159 P003.1081;12381 P003.1094;12479 P003.1083;12883 P003.1095;13242 P003.1085;12883 P003.1096;13242 P003.1087;14503 P003.1097;14564 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-407561) 67108864, degreeTerms% "06094 1;06099 -1;16531 -1;17300 -1;18639 -2;19557 -2;22921 -1;23286 -1;22119 -1;24297 -1;25870 -2;26779 -2;30461 -1;30945 -1;25140 -1;25195 -1;28284 -2;28371 -2;31354 -1;31704 -1;32097 -1;32566 -1;32685 -2;32829 -2;32940 -1;33067 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06099 R004.1383;16531 R004.1384;17300 R004.1385;18639 R004.1386;19557 R004.1387;18639 R004.1388;19557 R004.1389;22921 R004.1390;23286 R004.1391;22119 R004.1392;24297 R004.1393;25870 R004.1394;26779 R004.1395;25870 R004.1396;26779 R004.1397;30461 R004.1398;30945 R004.1399;25140 R004.1447;25195 R004.1401;28284 R004.1448;28371 R004.1403;28284 R004.1449;28371 R004.1405;31354 R004.1406;31704 R004.1407;32097 R004.1408;32566 R004.1409;32685 R004.1410;32829 R004.1411;32685 R004.1412;32829 R004.1413;32940 R004.1414;33067 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06880

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-206001) 16777216, degreeTerms% "06094 1;06098 -1;16746 -1;17300 -1;19409 -2;19557 -2;23221 -1;23286 -1;24178 -1;24297 -1;26547 -2;26779 -2;30896 -1;30945 -1;24565 -1;25195 -1;27559 -2;28371 -2;31655 -1;31704 -1;32531 -1;32566 -1;32751 -2;32829 -2;32998 -1;33067 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06098 R004.1383;16746 R004.1416;17300 R004.1385;19409 R004.1417;19557 R004.1387;19409 R004.1418;19557 R004.1389;23221 R004.1419;23286 R004.1391;24178 R004.1420;24297 R004.1393;26547 R004.1421;26779 R004.1395;26547 R004.1422;26779 R004.1397;30896 R004.1423;30945 R004.1399;24565 R004.1424;25195 R004.1401;27559 R004.1425;28371 R004.1403;27559 R004.1426;28371 R004.1405;31655 R004.1427;31704 R004.1407;32531 R004.1428;32566 R004.1409;32751 R004.1429;32829 R004.1411;32751 R004.1430;32829 R004.1413;32998 R004.1431;33067 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-143001) 67108864, degreeTerms% "06094 1;06097 -1;18393 -1;18639 -1;19409 -1;19557 -1;22682 -1;22921 -1;23221 -1;23286 -1;25744 -1;25870 -1;26547 -1;26779 -1;30421 -1;30461 -1;30896 -1;30945 -1;27422 -1;28284 -1;27559 -1;28371 -1;31314 -1;31354 -1;31655 -1;31704 -1;32619 -1;32685 -1;32751 -1;32829 -1;32882 -1;32940 -1;32998 -1;33067 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06097 R004.1432;18393 R004.1433;18639 R004.1386;19409 R004.1417;19557 R004.1387;22682 R004.1434;22921 R004.1390;23221 R004.1419;23286 R004.1391;25744 R004.1435;25870 R004.1394;26547 R004.1421;26779 R004.1395;30421 R004.1436;30461 R004.1398;30896 R004.1423;30945 R004.1399;27422 R004.1437;28284 R004.1448;27559 R004.1425;28371 R004.1403;31314 R004.1438;31354 R004.1406;31655 R004.1427;31704 R004.1407;32619 R004.1439;32685 R004.1410;32751 R004.1429;32829 R004.1411;32882 R004.1440;32940 R004.1414;32998 R004.1431;33067 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-143001) 67108864, degreeTerms% "06094 1;06097 -1;18393 -1;18639 -1;19409 -1;19557 -1;22682 -1;22921 -1;23221 -1;23286 -1;25744 -1;25870 -1;26547 -1;26779 -1;30421 -1;30461 -1;30896 -1;30945 -1;27422 -1;28284 -1;27559 -1;28371 -1;31314 -1;31354 -1;31655 -1;31704 -1;32619 -1;32685 -1;32751 -1;32829 -1;32882 -1;32940 -1;32998 -1;33067 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1000177) 67108864, degreeTerms% "06094 1;06096 -1;21773 -1;22119 -1;24178 -1;24297 -1;25744 -2;25870 -2;26547 -2;26779 -2;30421 -1;30461 -1;30896 -1;30945 -1;32063 -1;32097 -1;32531 -1;32566 -1;32619 -2;32685 -2;32751 -2;32829 -2;32882 -1;32940 -1;32998 -1;33067 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06096 R004.1383;21773 R004.1441;22119 R004.1392;24178 R004.1420;24297 R004.1393;25744 R004.1435;25870 R004.1394;26547 R004.1421;26779 R004.1395;25744 R004.1442;25870 R004.1396;26547 R004.1422;26779 R004.1397;30421 R004.1436;30461 R004.1398;30896 R004.1423;30945 R004.1399;32063 R004.1452;32097 R004.1408;32531 R004.1428;32566 R004.1409;32619 R004.1439;32685 R004.1410;32751 R004.1429;32829 R004.1411;32619 R004.1444;32685 R004.1412;32751 R004.1430;32829 R004.1413;32882 R004.1440;32940 R004.1414;32998 R004.1431;33067 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06094 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-734023) 33554432, degreeTerms% "06094 1;06095 -1;24161 -1;25140 -1;24565 -1;25195 -1;27422 -2;28284 -2;27559 -2;28371 -2;31314 -1;31354 -1;31655 -1;31704 -1;32063 -1;32097 -1;32531 -1;32566 -1;32619 -2;32685 -2;32751 -2;32829 -2;32882 -1;32940 -1;32998 -1;33067 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06095 R004.1383;24161 R004.1445;25140 R004.1447;24565 R004.1424;25195 R004.1401;27422 R004.1437;28284 R004.1448;27559 R004.1425;28371 R004.1403;27422 R004.1446;28284 R004.1449;27559 R004.1426;28371 R004.1405;31314 R004.1438;31354 R004.1406;31655 R004.1427;31704 R004.1407;32063 R004.1452;32097 R004.1408;32531 R004.1428;32566 R004.1409;32619 R004.1439;32685 R004.1410;32751 R004.1429;32829 R004.1411;32619 R004.1444;32685 R004.1412;32751 R004.1430;32829 R004.1413;32882 R004.1440;32940 R004.1414;32998 R004.1431;33067 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3409121) 33554432, degreeTerms% "02484 1;02487 -1;06105 -1;07323 -1;09664 -2;10110 -2;12872 -1;13187 -1;12387 -1;12484 -1;12904 -2;13263 -2;14529 -1;14590 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02487 P003.1073;06105 P003.1090;07323 P003.1075;09664 P003.1091;10110 P003.1077;09664 P003.1092;10110 P003.1079;12872 P003.1093;13187 P003.1081;12387 P003.1094;12484 P003.1083;12904 P003.1095;13263 P003.1085;12904 P003.1096;13263 P003.1087;14529 P003.1097;14590 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2742301) 67108864, degreeTerms% "02484 1;02491 -1;04884 -1;07323 -1;07347 -2;10110 -2;12469 -1;13187 -1;07381 -1;12484 -1;10159 -2;13263 -2;13314 -1;14590 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02491 P003.1073;04884 P003.1074;07323 P003.1075;07347 P003.1076;10110 P003.1077;07347 P003.1078;10110 P003.1079;12469 P003.1080;13187 P003.1081;07381 P003.1082;12484 P003.1083;10159 P003.1084;13263 P003.1085;10159 P003.1086;13263 P003.1087;13314 P003.1088;14590 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-528103) 33554432, degreeTerms% "02484 1;02486 -1;06122 -1;09664 -1;07347 -1;10110 -1;12363 -1;12872 -1;12469 -1;13187 -1;09687 -1;12904 -1;10159 -1;13263 -1;12955 -1;14529 -1;13314 -1;14590 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02486 P003.1098;06122 P003.1099;07347 P003.1076;09664 P003.1091;10110 P003.1077;12363 P003.1100;12469 P003.1080;12872 P003.1093;13187 P003.1081;09687 P003.1101;10159 P003.1084;12904 P003.1095;13263 P003.1085;12955 P003.1102;13314 P003.1088;14529 P003.1097;14590 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-528103) 33554432, degreeTerms% "02484 1;02486 -1;06122 -1;09664 -1;07347 -1;10110 -1;12363 -1;12872 -1;12469 -1;13187 -1;09687 -1;12904 -1;10159 -1;13263 -1;12955 -1;14529 -1;13314 -1;14590 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02484 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-737089) 16777216, degreeTerms% "02484 1;02485 -1;06197 -1;12387 -1;07381 -1;12484 -1;09687 -2;12904 -2;10159 -2;13263 -2;12955 -1;14529 -1;13314 -1;14590 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02485 P003.1073;06197 P003.1103;07381 P003.1082;12387 P003.1094;12484 P003.1083;09687 P003.1101;10159 P003.1084;12904 P003.1095;13263 P003.1085;09687 P003.1104;10159 P003.1086;12904 P003.1096;13263 P003.1087;12955 P003.1102;13314 P003.1088;14529 P003.1097;14590 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1035875) 67108864, degreeTerms% "06100 1;06105 -1;16532 -1;17301 -1;18640 -2;19559 -2;22922 -1;23288 -1;22122 -1;24298 -1;25873 -2;26782 -2;30464 -1;30948 -1;25141 -1;25199 -1;28286 -2;28376 -2;31357 -1;31707 -1;32098 -1;32567 -1;32686 -2;32830 -2;32941 -1;33068 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06105 R004.1383;16532 R004.1384;17301 R004.1385;18640 R004.1386;19559 R004.1387;18640 R004.1388;19559 R004.1389;22922 R004.1390;23288 R004.1391;22122 R004.1392;24298 R004.1393;25873 R004.1394;26782 R004.1395;25873 R004.1396;26782 R004.1397;30464 R004.1398;30948 R004.1399;25141 R004.1447;25199 R004.1401;28286 R004.1448;28376 R004.1403;28286 R004.1449;28376 R004.1405;31357 R004.1406;31707 R004.1407;32098 R004.1408;32567 R004.1409;32686 R004.1410;32830 R004.1411;32686 R004.1412;32830 R004.1413;32941 R004.1414;33068 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-70559) 4194304, degreeTerms% "06100 1;06104 -1;16750 -1;17301 -1;19410 -2;19559 -2;23222 -1;23288 -1;24182 -1;24298 -1;26550 -2;26782 -2;30899 -1;30948 -1;24569 -1;25199 -1;27563 -2;28376 -2;31658 -1;31707 -1;32532 -1;32567 -1;32752 -2;32830 -2;32999 -1;33068 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06104 R004.1383;16750 R004.1416;17301 R004.1385;19410 R004.1417;19559 R004.1387;19410 R004.1418;19559 R004.1389;23222 R004.1419;23288 R004.1391;24182 R004.1420;24298 R004.1393;26550 R004.1421;26782 R004.1395;26550 R004.1422;26782 R004.1397;30899 R004.1423;30948 R004.1399;24569 R004.1424;25199 R004.1401;27563 R004.1425;28376 R004.1403;27563 R004.1426;28376 R004.1405;31658 R004.1427;31707 R004.1407;32532 R004.1428;32567 R004.1409;32752 R004.1429;32830 R004.1411;32752 R004.1430;32830 R004.1413;32999 R004.1431;33068 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-713365) 67108864, degreeTerms% "06100 1;06103 -1;18390 -1;18640 -1;19410 -1;19559 -1;22683 -1;22922 -1;23222 -1;23288 -1;25743 -1;25873 -1;26550 -1;26782 -1;30424 -1;30464 -1;30899 -1;30948 -1;27426 -1;28286 -1;27563 -1;28376 -1;31317 -1;31357 -1;31658 -1;31707 -1;32620 -1;32686 -1;32752 -1;32830 -1;32883 -1;32941 -1;32999 -1;33068 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06103 R004.1432;18390 R004.1433;18640 R004.1386;19410 R004.1417;19559 R004.1387;22683 R004.1434;22922 R004.1390;23222 R004.1419;23288 R004.1391;25743 R004.1435;25873 R004.1394;26550 R004.1421;26782 R004.1395;30424 R004.1436;30464 R004.1398;30899 R004.1423;30948 R004.1399;27426 R004.1437;28286 R004.1448;27563 R004.1425;28376 R004.1403;31317 R004.1438;31357 R004.1406;31658 R004.1427;31707 R004.1407;32620 R004.1439;32686 R004.1410;32752 R004.1429;32830 R004.1411;32883 R004.1440;32941 R004.1414;32999 R004.1431;33068 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-713365) 67108864, degreeTerms% "06100 1;06103 -1;18390 -1;18640 -1;19410 -1;19559 -1;22683 -1;22922 -1;23222 -1;23288 -1;25743 -1;25873 -1;26550 -1;26782 -1;30424 -1;30464 -1;30899 -1;30948 -1;27426 -1;28286 -1;27563 -1;28376 -1;31317 -1;31357 -1;31658 -1;31707 -1;32620 -1;32686 -1;32752 -1;32830 -1;32883 -1;32941 -1;32999 -1;33068 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-188529) 8388608, degreeTerms% "06100 1;06102 -1;21776 -1;22122 -1;24182 -1;24298 -1;25743 -2;25873 -2;26550 -2;26782 -2;30424 -1;30464 -1;30899 -1;30948 -1;32064 -1;32098 -1;32532 -1;32567 -1;32620 -2;32686 -2;32752 -2;32830 -2;32883 -1;32941 -1;32999 -1;33068 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06102 R004.1383;21776 R004.1441;22122 R004.1392;24182 R004.1420;24298 R004.1393;25743 R004.1435;25873 R004.1394;26550 R004.1421;26782 R004.1395;25743 R004.1442;25873 R004.1396;26550 R004.1422;26782 R004.1397;30424 R004.1436;30464 R004.1398;30899 R004.1423;30948 R004.1399;32064 R004.1443;32098 R004.1408;32532 R004.1428;32567 R004.1409;32620 R004.1439;32686 R004.1410;32752 R004.1429;32830 R004.1411;32620 R004.1444;32686 R004.1412;32752 R004.1430;32830 R004.1413;32883 R004.1440;32941 R004.1414;32999 R004.1431;33068 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06100 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-926155) 67108864, degreeTerms% "06100 1;06101 -1;24163 -1;25141 -1;24569 -1;25199 -1;27426 -2;28286 -2;27563 -2;28376 -2;31317 -1;31357 -1;31658 -1;31707 -1;32064 -1;32098 -1;32532 -1;32567 -1;32620 -2;32686 -2;32752 -2;32830 -2;32883 -1;32941 -1;32999 -1;33068 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06101 R004.1383;24163 R004.1445;25141 R004.1447;24569 R004.1424;25199 R004.1401;27426 R004.1437;28286 R004.1448;27563 R004.1425;28376 R004.1403;27426 R004.1446;28286 R004.1449;27563 R004.1426;28376 R004.1405;31317 R004.1438;31357 R004.1406;31658 R004.1427;31707 R004.1407;32064 R004.1443;32098 R004.1408;32532 R004.1428;32567 R004.1409;32620 R004.1439;32686 R004.1410;32752 R004.1429;32830 R004.1411;32620 R004.1444;32686 R004.1412;32752 R004.1430;32830 R004.1413;32883 R004.1440;32941 R004.1414;32999 R004.1431;33068 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-748805) 16777216, degreeTerms% "02494 1;02495 -1;06111 -1;07389 -1;09737 -2;10209 -2;12989 -1;13348 -1;12426 -1;12509 -1;13026 -2;13385 -2;14533 -1;14594 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02495 P003.1073;06111 P003.1103;07389 P003.1082;12426 P003.1094;12509 P003.1083;09737 P003.1110;10209 P003.1107;13026 P003.1095;13385 P003.1085;09737 R004.1451;10209 P003.1108;13026 P003.1096;13385 P003.1087;12989 P003.1102;13348 P003.1088;14533 P003.1097;14594 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-24969) 4194304, degreeTerms% "02494 1;02502 -1;04897 -1;07389 -1;07404 -2;10209 -2;12498 -1;13348 -1;07387 -1;12509 -1;10205 -2;13385 -2;13345 -1;14594 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02502 P003.1073;04897 P003.1074;07387 P003.1075;07404 P003.1076;10205 P003.1077;07404 P003.1078;10205 P003.1079;12498 P003.1080;13345 P003.1081;07389 P003.1082;12509 P003.1083;10209 P003.1107;13385 P003.1085;10209 P003.1108;13385 P003.1087;13348 P003.1088;14594 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-743103) 67108864, degreeTerms% "02494 1;02497 -1;06204 -1;09737 -1;07404 -1;10209 -1;12408 -1;12989 -1;12498 -1;13348 -1;09733 -1;13026 -1;10205 -1;13385 -1;12986 -1;14533 -1;13345 -1;14594 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02497 P003.1098;06204 P003.1099;07404 P003.1076;09733 P003.1091;10205 P003.1077;12408 P003.1100;12498 P003.1080;12986 P003.1093;13345 P003.1081;09737 P003.1110;10209 P003.1107;13026 P003.1095;13385 P003.1085;12989 P003.1102;13348 P003.1088;14533 P003.1097;14594 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-743103) 67108864, degreeTerms% "02494 1;02497 -1;06204 -1;09737 -1;07404 -1;10209 -1;12408 -1;12989 -1;12498 -1;13348 -1;09733 -1;13026 -1;10205 -1;13385 -1;12986 -1;14533 -1;13345 -1;14594 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02494 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-666239) 67108864, degreeTerms% "02494 1;02500 -1;06108 -1;12426 -1;07387 -1;12509 -1;09733 -2;13026 -2;10205 -2;13385 -2;12986 -1;14533 -1;13345 -1;14594 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02500 P003.1073;06108 P003.1090;07387 P003.1075;09733 P003.1091;10205 P003.1077;09733 P003.1092;10205 P003.1079;12986 P003.1093;13345 P003.1081;12426 P003.1094;12509 P003.1083;13026 P003.1095;13385 P003.1085;13026 P003.1096;13385 P003.1087;14533 P003.1097;14594 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2701915) 67108864, degreeTerms% "06106 1;06111 -1;16533 -1;17302 -1;18650 -2;19569 -2;22931 -1;23297 -1;22108 -1;24300 -1;25884 -2;26794 -2;30465 -1;30949 -1;25149 -1;25232 -1;28303 -2;28423 -2;31358 -1;31708 -1;32099 -1;32568 -1;32687 -2;32831 -2;32942 -1;33069 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06111 R004.1383;16533 R004.1384;17302 R004.1385;18650 R004.1386;19569 R004.1387;18650 R004.1388;19569 R004.1389;22931 R004.1390;23297 R004.1391;22108 R004.1392;24300 R004.1393;25884 R004.1394;26794 R004.1395;25884 R004.1396;26794 R004.1397;30465 R004.1398;30949 R004.1399;25149 R004.1400;25232 R004.1401;28303 R004.1402;28423 R004.1403;28303 R004.1404;28423 R004.1405;31358 R004.1453;31708 R004.1454;32099 R004.1408;32568 R004.1409;32687 R004.1410;32831 R004.1411;32687 R004.1412;32831 R004.1413;32942 R004.1414;33069 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-7641) 2097152, degreeTerms% "06106 1;06110 -1;16767 -1;17302 -1;19411 -2;19569 -2;23223 -1;23297 -1;24183 -1;24300 -1;26552 -2;26794 -2;30900 -1;30949 -1;24593 -1;25232 -1;27600 -2;28423 -2;31667 -1;31708 -1;32533 -1;32568 -1;32753 -2;32831 -2;33000 -1;33069 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06110 R004.1383;16767 R004.1416;17302 R004.1385;19411 R004.1417;19569 R004.1387;19411 R004.1418;19569 R004.1389;23223 R004.1419;23297 R004.1391;24183 R004.1420;24300 R004.1393;26552 R004.1421;26794 R004.1395;26552 R004.1422;26794 R004.1397;30900 R004.1423;30949 R004.1399;24593 R004.1424;25232 R004.1401;27600 R004.1425;28423 R004.1403;27600 R004.1426;28423 R004.1405;31667 R004.1427;31708 R004.1454;32533 R004.1428;32568 R004.1409;32753 R004.1429;32831 R004.1411;32753 R004.1430;32831 R004.1413;33000 R004.1431;33069 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-20377) 16777216, degreeTerms% "06106 1;06109 -1;18394 -1;18650 -1;19411 -1;19569 -1;22685 -1;22931 -1;23223 -1;23297 -1;25747 -1;25884 -1;26552 -1;26794 -1;30425 -1;30465 -1;30900 -1;30949 -1;27440 -1;28303 -1;27600 -1;28423 -1;31325 -1;31358 -1;31667 -1;31708 -1;32621 -1;32687 -1;32753 -1;32831 -1;32884 -1;32942 -1;33000 -1;33069 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06109 R004.1432;18394 R004.1433;18650 R004.1386;19411 R004.1417;19569 R004.1387;22685 R004.1434;22931 R004.1390;23223 R004.1419;23297 R004.1391;25747 R004.1435;25884 R004.1394;26552 R004.1421;26794 R004.1395;30425 R004.1436;30465 R004.1398;30900 R004.1423;30949 R004.1399;27440 R004.1437;28303 R004.1402;27600 R004.1425;28423 R004.1403;31325 R004.1438;31358 R004.1453;31667 R004.1427;31708 R004.1454;32621 R004.1439;32687 R004.1410;32753 R004.1429;32831 R004.1411;32884 R004.1440;32942 R004.1414;33000 R004.1431;33069 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-20377) 16777216, degreeTerms% "06106 1;06109 -1;18394 -1;18650 -1;19411 -1;19569 -1;22685 -1;22931 -1;23223 -1;23297 -1;25747 -1;25884 -1;26552 -1;26794 -1;30425 -1;30465 -1;30900 -1;30949 -1;27440 -1;28303 -1;27600 -1;28423 -1;31325 -1;31358 -1;31667 -1;31708 -1;32621 -1;32687 -1;32753 -1;32831 -1;32884 -1;32942 -1;33000 -1;33069 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1056283) 67108864, degreeTerms% "06106 1;06108 -1;21766 -1;22108 -1;24183 -1;24300 -1;25747 -2;25884 -2;26552 -2;26794 -2;30425 -1;30465 -1;30900 -1;30949 -1;32065 -1;32099 -1;32533 -1;32568 -1;32621 -2;32687 -2;32753 -2;32831 -2;32884 -1;32942 -1;33000 -1;33069 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06108 R004.1383;21766 R004.1441;22108 R004.1392;24183 R004.1420;24300 R004.1393;25747 R004.1435;25884 R004.1394;26552 R004.1421;26794 R004.1395;25747 R004.1442;25884 R004.1396;26552 R004.1422;26794 R004.1397;30425 R004.1436;30465 R004.1398;30900 R004.1423;30949 R004.1399;32065 R004.1452;32099 R004.1408;32533 R004.1428;32568 R004.1409;32621 R004.1439;32687 R004.1410;32753 R004.1429;32831 R004.1411;32621 R004.1444;32687 R004.1412;32753 R004.1430;32831 R004.1413;32884 R004.1440;32942 R004.1414;33000 R004.1431;33069 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06106 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-383569) 67108864, degreeTerms% "06106 1;06107 -1;24172 -1;25149 -1;24593 -1;25232 -1;27440 -2;28303 -2;27600 -2;28423 -2;31325 -1;31358 -1;31667 -1;31708 -1;32065 -1;32099 -1;32533 -1;32568 -1;32621 -2;32687 -2;32753 -2;32831 -2;32884 -1;32942 -1;33000 -1;33069 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06107 R004.1383;24172 R004.1445;25149 R004.1400;24593 R004.1424;25232 R004.1401;27440 R004.1437;28303 R004.1402;27600 R004.1425;28423 R004.1403;27440 R004.1446;28303 R004.1404;27600 R004.1426;28423 R004.1405;31325 R004.1438;31358 R004.1453;31667 R004.1427;31708 R004.1454;32065 R004.1452;32099 R004.1408;32533 R004.1428;32568 R004.1409;32621 R004.1439;32687 R004.1410;32753 R004.1429;32831 R004.1411;32621 R004.1444;32687 R004.1412;32753 R004.1430;32831 R004.1413;32884 R004.1440;32942 R004.1414;33000 R004.1431;33069 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-238621) 67108864, degreeTerms% "06112 1;06117 -1;16534 -1;17304 -1;18651 -2;19570 -2;22932 -1;23298 -1;22111 -1;24302 -1;25885 -2;26795 -2;30466 -1;30950 -1;25144 -1;25229 -1;28297 -2;28419 -2;31359 -1;31709 -1;32100 -1;32569 -1;32688 -2;32832 -2;32943 -1;33070 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06117 R004.1383;16534 R004.1384;17304 R004.1385;18651 R004.1386;19570 R004.1387;18651 R004.1388;19570 R004.1389;22932 R004.1390;23298 R004.1391;22111 R004.1392;24302 R004.1393;25885 R004.1394;26795 R004.1395;25885 R004.1396;26795 R004.1397;30466 R004.1398;30950 R004.1399;25144 R004.1400;25229 R004.1401;28297 R004.1402;28419 R004.1403;28297 R004.1404;28419 R004.1405;31359 R004.1406;31709 R004.1407;32100 R004.1408;32569 R004.1409;32688 R004.1410;32832 R004.1411;32688 R004.1412;32832 R004.1413;32943 R004.1414;33070 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-548855) 67108864, degreeTerms% "06112 1;06116 -1;16768 -1;17304 -1;19412 -2;19570 -2;23224 -1;23298 -1;24184 -1;24302 -1;26553 -2;26795 -2;30901 -1;30950 -1;24590 -1;25229 -1;27596 -2;28419 -2;31660 -1;31709 -1;32534 -1;32569 -1;32754 -2;32832 -2;33001 -1;33070 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06116 R004.1383;16768 R004.1416;17304 R004.1385;19412 R004.1417;19570 R004.1387;19412 R004.1418;19570 R004.1389;23224 R004.1419;23298 R004.1391;24184 R004.1420;24302 R004.1393;26553 R004.1421;26795 R004.1395;26553 R004.1422;26795 R004.1397;30901 R004.1423;30950 R004.1399;24590 R004.1424;25229 R004.1401;27596 R004.1425;28419 R004.1403;27596 R004.1426;28419 R004.1405;31660 R004.1427;31709 R004.1407;32534 R004.1428;32569 R004.1409;32754 R004.1429;32832 R004.1411;32754 R004.1430;32832 R004.1413;33001 R004.1431;33070 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-60983) 16777216, degreeTerms% "06112 1;06115 -1;18395 -1;18651 -1;19412 -1;19570 -1;22686 -1;22932 -1;23224 -1;23298 -1;25748 -1;25885 -1;26553 -1;26795 -1;30426 -1;30466 -1;30901 -1;30950 -1;27436 -1;28297 -1;27596 -1;28419 -1;31319 -1;31359 -1;31660 -1;31709 -1;32622 -1;32688 -1;32754 -1;32832 -1;32885 -1;32943 -1;33001 -1;33070 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06115 R004.1432;18395 R004.1433;18651 R004.1386;19412 R004.1417;19570 R004.1387;22686 R004.1434;22932 R004.1390;23224 R004.1419;23298 R004.1391;25748 R004.1435;25885 R004.1394;26553 R004.1421;26795 R004.1395;30426 R004.1436;30466 R004.1398;30901 R004.1423;30950 R004.1399;27436 R004.1437;28297 R004.1402;27596 R004.1425;28419 R004.1403;31319 R004.1438;31359 R004.1406;31660 R004.1427;31709 R004.1407;32622 R004.1439;32688 R004.1410;32754 R004.1429;32832 R004.1411;32885 R004.1440;32943 R004.1414;33001 R004.1431;33070 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-60983) 16777216, degreeTerms% "06112 1;06115 -1;18395 -1;18651 -1;19412 -1;19570 -1;22686 -1;22932 -1;23224 -1;23298 -1;25748 -1;25885 -1;26553 -1;26795 -1;30426 -1;30466 -1;30901 -1;30950 -1;27436 -1;28297 -1;27596 -1;28419 -1;31319 -1;31359 -1;31660 -1;31709 -1;32622 -1;32688 -1;32754 -1;32832 -1;32885 -1;32943 -1;33001 -1;33070 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (75237) 67108864, degreeTerms% "06112 1;06114 -1;21768 -1;22111 -1;24184 -1;24302 -1;25748 -2;25885 -2;26553 -2;26795 -2;30426 -1;30466 -1;30901 -1;30950 -1;32066 -1;32100 -1;32534 -1;32569 -1;32622 -2;32688 -2;32754 -2;32832 -2;32885 -1;32943 -1;33001 -1;33070 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06114 R004.1383;21768 R004.1441;22111 R004.1392;24184 R004.1420;24302 R004.1393;25748 R004.1435;25885 R004.1394;26553 R004.1421;26795 R004.1395;25748 R004.1442;25885 R004.1396;26553 R004.1422;26795 R004.1397;30426 R004.1436;30466 R004.1398;30901 R004.1423;30950 R004.1399;32066 R004.1443;32100 R004.1408;32534 R004.1428;32569 R004.1409;32622 R004.1439;32688 R004.1410;32754 R004.1429;32832 R004.1411;32622 R004.1444;32688 R004.1412;32754 R004.1430;32832 R004.1413;32885 R004.1440;32943 R004.1414;33001 R004.1431;33070 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows06896
end
