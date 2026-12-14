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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P010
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06112 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-73865) 33554432, degreeTerms% "06112 1;06113 -1;24151 -1;25144 -1;24590 -1;25229 -1;27436 -2;28297 -2;27596 -2;28419 -2;31319 -1;31359 -1;31660 -1;31709 -1;32066 -1;32100 -1;32534 -1;32569 -1;32622 -2;32688 -2;32754 -2;32832 -2;32885 -1;32943 -1;33001 -1;33070 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06113 R004.1383;24151 R004.1445;25144 R004.1400;24590 R004.1424;25229 R004.1401;27436 R004.1437;28297 R004.1402;27596 R004.1425;28419 R004.1403;27436 R004.1446;28297 R004.1404;27596 R004.1426;28419 R004.1405;31319 R004.1438;31359 R004.1406;31660 R004.1427;31709 R004.1407;32066 R004.1443;32100 R004.1408;32534 R004.1428;32569 R004.1409;32622 R004.1439;32688 R004.1410;32754 R004.1429;32832 R004.1411;32622 R004.1444;32688 R004.1412;32754 R004.1430;32832 R004.1413;32885 R004.1440;32943 R004.1414;33001 R004.1431;33070 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1127655) 33554432, degreeTerms% "02480 1;02482 -1;06124 -1;07348 -1;09663 -1;10109 -1;09690 -1;10162 -1;12906 -1;13265 -1;12362 -1;12468 -1;12870 -1;13185 -1;12956 -1;13315 -1;14528 -1;14589 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02482 P003.1073;06124 P003.1106;07348 P003.1078;09663 P003.1092;10109 P003.1079;12362 P003.1100;12468 P003.1080;12870 P003.1093;13185 P003.1081;09690 P003.1104;10162 P003.1086;12906 P003.1096;13265 P003.1087;12956 P003.1102;13315 P003.1088;14528 P003.1097;14589 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1282103) 67108864, degreeTerms% "02480 1;02490 -1;04883 -1;07348 -1;07322 -1;10109 -1;07382 -1;10162 -1;12482 -1;13265 -1;07345 -1;12468 -1;10107 -1;13185 -1;10158 -1;13315 -1;13261 -1;14589 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02490 P003.1073;04883 P003.1074;07322 P003.1075;07345 P003.1076;10107 P003.1077;07348 P003.1078;10109 P003.1079;12468 P003.1080;13185 P003.1081;07382 P003.1082;12482 P003.1083;10158 P003.1084;13261 P003.1085;10162 P003.1086;13265 P003.1087;13315 P003.1088;14589 P003.1089"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-277421) 33554432, degreeTerms% "02480 1;02486 -1;06103 -1;09663 -1;07322 -1;10109 -1;12384 -1;12906 -1;12482 -1;13265 -1;09661 -1;12870 -1;10107 -1;13185 -1;12902 -1;14528 -1;13261 -1;14589 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02486 P003.1073;06103 P003.1090;07322 P003.1075;09661 P003.1091;10107 P003.1077;09663 P003.1092;10109 P003.1079;12870 P003.1093;13185 P003.1081;12384 P003.1094;12482 P003.1083;12902 P003.1095;13261 P003.1085;12906 P003.1096;13265 P003.1087;14528 P003.1097;14589 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1539273) 67108864, degreeTerms% "02480 1;02481 -1;06198 -1;09690 -1;07382 -1;10162 -1;12384 -1;12906 -1;12482 -1;13265 -1;09686 -1;12956 -1;10158 -1;13315 -1;12902 -1;14528 -1;13261 -1;14589 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02481 P003.1073;06198 P003.1103;07382 P003.1082;12384 P003.1094;12482 P003.1083;09686 P003.1101;10158 P003.1084;12902 P003.1095;13261 P003.1085;09690 P003.1104;10162 P003.1086;12906 P003.1096;13265 P003.1087;12956 P003.1102;13315 P003.1088;14528 P003.1097;14589 P003.1089"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02480 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1369365) 67108864, degreeTerms% "02480 1;02483 -1;06120 -1;12362 -1;07345 -1;12468 -1;09661 -1;12870 -1;10107 -1;13185 -1;09686 -1;12956 -1;10158 -1;13315 -1;12902 -1;14528 -1;13261 -1;14589 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02483 P003.1073;06120 P003.1099;07345 P003.1076;09661 P003.1091;10107 P003.1077;12362 P003.1100;12468 P003.1080;12870 P003.1093;13185 P003.1081;09686 P003.1101;10158 P003.1084;12902 P003.1095;13261 P003.1085;12956 P003.1102;13315 P003.1088;14528 P003.1097;14589 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2839701) 67108864, degreeTerms% "06118 1;06124 -1;16535 -1;17305 -1;18652 -1;19571 -1;18653 -1;19573 -1;22933 -1;23300 -1;22114 -1;24303 -1;25886 -1;26796 -1;25888 -1;26799 -1;30467 -1;30952 -1;25146 -1;25207 -1;28292 -1;28384 -1;28299 -1;28401 -1;31362 -1;31713 -1;32103 -1;32572 -1;32689 -1;32833 -1;32690 -1;32834 -1;32944 -1;33071 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06124 R004.1383;16535 R004.1384;17305 R004.1385;18652 R004.1386;19571 R004.1387;18653 R004.1388;19573 R004.1389;22933 R004.1390;23300 R004.1391;22114 R004.1392;24303 R004.1393;25886 R004.1394;26796 R004.1395;25888 R004.1396;26799 R004.1397;30467 R004.1398;30952 R004.1399;25146 R004.1447;25207 R004.1401;28292 R004.1448;28384 R004.1403;28299 R004.1449;28401 R004.1405;31362 R004.1453;31713 R004.1454;32103 R004.1408;32572 R004.1409;32689 R004.1410;32833 R004.1411;32690 R004.1412;32834 R004.1413;32944 R004.1414;33071 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-660667) 33554432, degreeTerms% "06118 1;06123 -1;16755 -1;17305 -1;19413 -1;19571 -1;19414 -1;19573 -1;23225 -1;23300 -1;24186 -1;24303 -1;26554 -1;26796 -1;26557 -1;26799 -1;30903 -1;30952 -1;24575 -1;25207 -1;27570 -1;28384 -1;27585 -1;28401 -1;31669 -1;31713 -1;32537 -1;32572 -1;32755 -1;32833 -1;32756 -1;32834 -1;33002 -1;33071 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06123 R004.1383;16755 R004.1416;17305 R004.1385;19413 R004.1417;19571 R004.1387;19414 R004.1418;19573 R004.1389;23225 R004.1419;23300 R004.1391;24186 R004.1420;24303 R004.1393;26554 R004.1421;26796 R004.1395;26557 R004.1422;26799 R004.1397;30903 R004.1423;30952 R004.1399;24575 R004.1424;25207 R004.1401;27570 R004.1425;28384 R004.1403;27585 R004.1426;28401 R004.1405;31669 R004.1427;31713 R004.1454;32537 R004.1428;32572 R004.1409;32755 R004.1429;32833 R004.1411;32756 R004.1430;32834 R004.1413;33002 R004.1431;33071 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-91911) 16777216, degreeTerms% "06118 1;06122 -1;18390 -1;18652 -1;19413 -1;19571 -1;22687 -1;22933 -1;23225 -1;23300 -1;25749 -1;25886 -1;26554 -1;26796 -1;30427 -1;30467 -1;30903 -1;30952 -1;27426 -1;28292 -1;27570 -1;28384 -1;31326 -1;31362 -1;31669 -1;31713 -1;32623 -1;32689 -1;32755 -1;32833 -1;32886 -1;32944 -1;33002 -1;33071 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06122 R004.1383;18390 R004.1455;18652 R004.1386;19413 R004.1417;19571 R004.1387;22687 R004.1434;22933 R004.1390;23225 R004.1419;23300 R004.1391;25749 R004.1435;25886 R004.1394;26554 R004.1421;26796 R004.1395;30427 R004.1436;30467 R004.1398;30903 R004.1423;30952 R004.1399;27426 R004.1456;28292 R004.1448;27570 R004.1425;28384 R004.1403;31326 R004.1438;31362 R004.1453;31669 R004.1427;31713 R004.1454;32623 R004.1439;32689 R004.1410;32755 R004.1429;32833 R004.1411;32886 R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1305749) 33554432, degreeTerms% "06118 1;06121 -1;18398 -1;18653 -1;19414 -1;19573 -1;22687 -1;22933 -1;23225 -1;23300 -1;25753 -1;25888 -1;26557 -1;26799 -1;30427 -1;30467 -1;30903 -1;30952 -1;27431 -1;28299 -1;27585 -1;28401 -1;31326 -1;31362 -1;31669 -1;31713 -1;32624 -1;32690 -1;32756 -1;32834 -1;32886 -1;32944 -1;33002 -1;33071 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06121 R004.1383;18398 R004.1450;18653 R004.1388;19414 R004.1418;19573 R004.1389;22687 R004.1434;22933 R004.1390;23225 R004.1419;23300 R004.1391;25753 R004.1442;25888 R004.1396;26557 R004.1422;26799 R004.1397;30427 R004.1436;30467 R004.1398;30903 R004.1423;30952 R004.1399;27431 R004.1446;28299 R004.1449;27585 R004.1426;28401 R004.1405;31326 R004.1438;31362 R004.1453;31669 R004.1427;31713 R004.1454;32624 R004.1444;32690 R004.1412;32756 R004.1430;32834 R004.1413;32886 R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-242513) 33554432, degreeTerms% "06118 1;06120 -1;21769 -1;22114 -1;24186 -1;24303 -1;25749 -1;25886 -1;26554 -1;26796 -1;25753 -1;25888 -1;26557 -1;26799 -1;30427 -1;30467 -1;30903 -1;30952 -1;32068 -1;32103 -1;32537 -1;32572 -1;32623 -1;32689 -1;32755 -1;32833 -1;32624 -1;32690 -1;32756 -1;32834 -1;32886 -1;32944 -1;33002 -1;33071 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06120 R004.1383;21769 R004.1441;22114 R004.1392;24186 R004.1420;24303 R004.1393;25749 R004.1435;25886 R004.1394;26554 R004.1421;26796 R004.1395;25753 R004.1442;25888 R004.1396;26557 R004.1422;26799 R004.1397;30427 R004.1436;30467 R004.1398;30903 R004.1423;30952 R004.1399;32068 R004.1452;32103 R004.1408;32537 R004.1428;32572 R004.1409;32623 R004.1439;32689 R004.1410;32755 R004.1429;32833 R004.1411;32624 R004.1444;32690 R004.1412;32756 R004.1430;32834 R004.1413;32886 R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06118 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-20153) 1048576, degreeTerms% "06118 1;06119 -1;24167 -1;25146 -1;24575 -1;25207 -1;27426 -1;28292 -1;27570 -1;28384 -1;27431 -1;28299 -1;27585 -1;28401 -1;31326 -1;31362 -1;31669 -1;31713 -1;32068 -1;32103 -1;32537 -1;32572 -1;32623 -1;32689 -1;32755 -1;32833 -1;32624 -1;32690 -1;32756 -1;32834 -1;32886 -1;32944 -1;33002 -1;33071 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06119 R004.1383;24167 R004.1445;25146 R004.1447;24575 R004.1424;25207 R004.1401;27426 R004.1456;28292 R004.1448;27570 R004.1425;28384 R004.1403;27431 R004.1446;28299 R004.1449;27585 R004.1426;28401 R004.1405;31326 R004.1438;31362 R004.1453;31669 R004.1427;31713 R004.1454;32068 R004.1452;32103 R004.1408;32537 R004.1428;32572 R004.1409;32623 R004.1439;32689 R004.1410;32755 R004.1429;32833 R004.1411;32624 R004.1444;32690 R004.1412;32756 R004.1430;32834 R004.1413;32886 R004.1440;32944 R004.1414;33002 R004.1431;33071 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-31367) 67108864, degreeTerms% "02462 1;02463 -1;06130 -1;07371 -1;09703 -2;10175 -2;12945 -1;13304 -1;12392 -1;12489 -1;12924 -2;13283 -2;14521 -1;14582 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02463 P003.1073;06130 P003.1103;07371 P003.1082;12392 P003.1094;12489 P003.1083;09703 P003.1101;10175 P003.1084;12924 P003.1095;13283 P003.1085;09703 P003.1104;10175 P003.1086;12924 P003.1096;13283 P003.1087;12945 P003.1102;13304 P003.1088;14521 P003.1097;14582 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-739813) 67108864, degreeTerms% "02462 1;02473 -1;04876 -1;07371 -1;07352 -2;10175 -2;12461 -1;13304 -1;07316 -1;12489 -1;10092 -2;13283 -2;13171 -1;14582 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02473 P003.1073;04876 P003.1074;07316 P003.1075;07352 P003.1076;10092 P003.1077;07352 P003.1078;10092 P003.1079;12461 P003.1080;13171 P003.1081;07371 P003.1082;12489 P003.1083;10175 P003.1084;13283 P003.1085;10175 P003.1086;13283 P003.1087;13304 P003.1088;14582 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-254779) 67108864, degreeTerms% "02462 1;02465 -1;06185 -1;09703 -1;07352 -1;10175 -1;12354 -1;12945 -1;12461 -1;13304 -1;09646 -1;12924 -1;10092 -1;13283 -1;12856 -1;14521 -1;13171 -1;14582 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02465 P003.1098;06185 P003.1099;07352 P003.1076;09646 P003.1091;10092 P003.1077;12354 P003.1100;12461 P003.1080;12856 P003.1093;13171 P003.1081;09703 P003.1101;10175 P003.1084;12924 P003.1095;13283 P003.1085;12945 P003.1102;13304 P003.1088;14521 P003.1097;14582 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-254779) 67108864, degreeTerms% "02462 1;02465 -1;06185 -1;09703 -1;07352 -1;10175 -1;12354 -1;12945 -1;12461 -1;13304 -1;09646 -1;12924 -1;10092 -1;13283 -1;12856 -1;14521 -1;13171 -1;14582 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02462 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (226631) 67108864, degreeTerms% "02462 1;02469 -1;06077 -1;12392 -1;07316 -1;12489 -1;09646 -2;12924 -2;10092 -2;13283 -2;12856 -1;14521 -1;13171 -1;14582 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02469 P003.1073;06077 P003.1090;07316 P003.1075;09646 P003.1091;10092 P003.1077;09646 P003.1092;10092 P003.1079;12856 P003.1093;13171 P003.1081;12392 P003.1094;12489 P003.1083;12924 P003.1095;13283 P003.1085;12924 P003.1096;13283 P003.1087;14521 P003.1097;14582 P003.1089"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1602965) 67108864, degreeTerms% "06125 1;06130 -1;16536 -1;17306 -1;18654 -2;19574 -2;22934 -1;23301 -1;22112 -1;24304 -1;25887 -2;26798 -2;30468 -1;30953 -1;25150 -1;25220 -1;28304 -2;28408 -2;31363 -1;31714 -1;32104 -1;32573 -1;32691 -2;32835 -2;32945 -1;33072 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06130 R004.1383;16536 R004.1384;17306 R004.1385;18654 R004.1386;19574 R004.1387;18654 R004.1388;19574 R004.1389;22934 R004.1390;23301 R004.1391;22112 R004.1392;24304 R004.1393;25887 R004.1394;26798 R004.1395;25887 R004.1396;26798 R004.1397;30468 R004.1398;30953 R004.1399;25150 R004.1400;25220 R004.1401;28304 R004.1402;28408 R004.1403;28304 R004.1404;28408 R004.1405;31363 R004.1453;31714 R004.1454;32104 R004.1408;32573 R004.1409;32691 R004.1410;32835 R004.1411;32691 R004.1412;32835 R004.1413;32945 R004.1414;33072 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1861839) 67108864, degreeTerms% "06125 1;06129 -1;16760 -1;17306 -1;19415 -2;19574 -2;23226 -1;23301 -1;24185 -1;24304 -1;26556 -2;26798 -2;30904 -1;30953 -1;24586 -1;25220 -1;27591 -2;28408 -2;31670 -1;31714 -1;32538 -1;32573 -1;32757 -2;32835 -2;33003 -1;33072 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06129 R004.1383;16760 R004.1416;17306 R004.1385;19415 R004.1417;19574 R004.1387;19415 R004.1418;19574 R004.1389;23226 R004.1419;23301 R004.1391;24185 R004.1420;24304 R004.1393;26556 R004.1421;26798 R004.1395;26556 R004.1422;26798 R004.1397;30904 R004.1423;30953 R004.1399;24586 R004.1424;25220 R004.1401;27591 R004.1425;28408 R004.1403;27591 R004.1426;28408 R004.1405;31670 R004.1427;31714 R004.1454;32538 R004.1428;32573 R004.1409;32757 R004.1429;32835 R004.1411;32757 R004.1430;32835 R004.1413;33003 R004.1431;33072 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-83605) 8388608, degreeTerms% "06125 1;06128 -1;18399 -1;18654 -1;19415 -1;19574 -1;22688 -1;22934 -1;23226 -1;23301 -1;25752 -1;25887 -1;26556 -1;26798 -1;30428 -1;30468 -1;30904 -1;30953 -1;27433 -1;28304 -1;27591 -1;28408 -1;31327 -1;31363 -1;31670 -1;31714 -1;32625 -1;32691 -1;32757 -1;32835 -1;32887 -1;32945 -1;33003 -1;33072 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06128 R004.1432;18399 R004.1433;18654 R004.1386;19415 R004.1417;19574 R004.1387;22688 R004.1434;22934 R004.1390;23226 R004.1419;23301 R004.1391;25752 R004.1435;25887 R004.1394;26556 R004.1421;26798 R004.1395;30428 R004.1436;30468 R004.1398;30904 R004.1423;30953 R004.1399;27433 R004.1456;28304 R004.1402;27591 R004.1425;28408 R004.1403;31327 R004.1438;31363 R004.1453;31670 R004.1427;31714 R004.1454;32625 R004.1439;32691 R004.1410;32757 R004.1429;32835 R004.1411;32887 R004.1440;32945 R004.1414;33003 R004.1431;33072 R004.1415"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-83605) 8388608, degreeTerms% "06125 1;06128 -1;18399 -1;18654 -1;19415 -1;19574 -1;22688 -1;22934 -1;23226 -1;23301 -1;25752 -1;25887 -1;26556 -1;26798 -1;30428 -1;30468 -1;30904 -1;30953 -1;27433 -1;28304 -1;27591 -1;28408 -1;31327 -1;31363 -1;31670 -1;31714 -1;32625 -1;32691 -1;32757 -1;32835 -1;32887 -1;32945 -1;33003 -1;33072 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (13091) 67108864, degreeTerms% "06125 1;06127 -1;21767 -1;22112 -1;24185 -1;24304 -1;25752 -2;25887 -2;26556 -2;26798 -2;30428 -1;30468 -1;30904 -1;30953 -1;32058 -1;32104 -1;32538 -1;32573 -1;32625 -2;32691 -2;32757 -2;32835 -2;32887 -1;32945 -1;33003 -1;33072 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06127 R004.1383;21767 R004.1457;22112 R004.1392;24185 R004.1420;24304 R004.1393;25752 R004.1435;25887 R004.1394;26556 R004.1421;26798 R004.1395;25752 R004.1442;25887 R004.1396;26556 R004.1422;26798 R004.1397;30428 R004.1436;30468 R004.1398;30904 R004.1423;30953 R004.1399;32058 R004.1452;32104 R004.1408;32538 R004.1428;32573 R004.1409;32625 R004.1439;32691 R004.1410;32757 R004.1429;32835 R004.1411;32625 R004.1444;32691 R004.1412;32757 R004.1430;32835 R004.1413;32887 R004.1440;32945 R004.1414;33003 R004.1431;33072 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06125 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1174049) 67108864, degreeTerms% "06125 1;06126 -1;24170 -1;25150 -1;24586 -1;25220 -1;27433 -2;28304 -2;27591 -2;28408 -2;31327 -1;31363 -1;31670 -1;31714 -1;32058 -1;32104 -1;32538 -1;32573 -1;32625 -2;32691 -2;32757 -2;32835 -2;32887 -1;32945 -1;33003 -1;33072 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06126 R004.1383;24170 R004.1445;25150 R004.1400;24586 R004.1424;25220 R004.1401;27433 R004.1456;28304 R004.1402;27591 R004.1425;28408 R004.1403;27433 R004.1458;28304 R004.1404;27591 R004.1426;28408 R004.1405;31327 R004.1438;31363 R004.1453;31670 R004.1427;31714 R004.1454;32058 R004.1452;32104 R004.1408;32538 R004.1428;32573 R004.1409;32625 R004.1439;32691 R004.1410;32757 R004.1429;32835 R004.1411;32625 R004.1444;32691 R004.1412;32757 R004.1430;32835 R004.1413;32887 R004.1440;32945 R004.1414;33003 R004.1431;33072 R004.1415"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-648881) 33554432, degreeTerms% "02506 1;02507 -1;06136 -1;07400 -1;09742 -2;10214 -2;13002 -1;13361 -1;12415 -1;12504 -1;13000 -2;13359 -2;14537 -1;14598 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02507 P003.1073;06136 P003.1103;07400 P003.1082;12415 P003.1094;12504 P003.1083;09742 P003.1101;10214 P003.1084;13000 P003.1095;13359 P003.1085;09742 P003.1104;10214 P003.1086;13000 P003.1096;13359 P003.1087;13002 P003.1102;13361 P003.1088;14537 P003.1097;14598 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-779323) 67108864, degreeTerms% "02506 1;02511 -1;04902 -1;07400 -1;07399 -2;10214 -2;12502 -1;13361 -1;07398 -1;12504 -1;10212 -2;13359 -2;13358 -1;14598 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02511 P003.1073;04902 P003.1074;07398 P003.1075;07399 P003.1076;10212 P003.1077;07399 P003.1078;10212 P003.1079;12502 P003.1080;13358 P003.1081;07400 P003.1082;12504 P003.1083;10214 P003.1084;13359 P003.1085;10214 P003.1086;13359 P003.1087;13361 P003.1088;14598 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-370321) 67108864, degreeTerms% "02506 1;02508 -1;06134 -1;09742 -1;07399 -1;10214 -1;12413 -1;13002 -1;12502 -1;13361 -1;09740 -1;13000 -1;10212 -1;13359 -1;12999 -1;14537 -1;13358 -1;14598 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02508 P003.1098;06134 P003.1099;07399 P003.1076;09740 P003.1091;10212 P003.1077;12413 P003.1100;12502 P003.1080;12999 P003.1093;13358 P003.1081;09742 P003.1101;10214 P003.1084;13000 P003.1095;13359 P003.1085;13002 P003.1102;13361 P003.1088;14537 P003.1097;14598 P003.1089"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-370321) 67108864, degreeTerms% "02506 1;02508 -1;06134 -1;09742 -1;07399 -1;10214 -1;12413 -1;13002 -1;12502 -1;13361 -1;09740 -1;13000 -1;10212 -1;13359 -1;12999 -1;14537 -1;13358 -1;14598 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02506 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-127197) 16777216, degreeTerms% "02506 1;02509 -1;06133 -1;12415 -1;07398 -1;12504 -1;09740 -2;13000 -2;10212 -2;13359 -2;12999 -1;14537 -1;13358 -1;14598 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02509 P003.1105;06133 P003.1090;07398 P003.1075;09740 P003.1091;10212 P003.1077;09740 P003.1092;10212 P003.1079;12999 P003.1093;13358 P003.1081;12415 P003.1094;12504 P003.1083;13000 P003.1095;13359 P003.1085;13000 P003.1096;13359 P003.1087;14537 P003.1097;14598 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1612003) 33554432, degreeTerms% "06131 1;06136 -1;16537 -1;17308 -1;18655 -2;19576 -2;22935 -1;23303 -1;22115 -1;24306 -1;25890 -2;26801 -2;30469 -1;30954 -1;25152 -1;25233 -1;28307 -2;28425 -2;31364 -1;31715 -1;32105 -1;32574 -1;32692 -2;32836 -2;32946 -1;33073 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06136 R004.1383;16537 R004.1384;17308 R004.1385;18655 R004.1386;19576 R004.1387;18655 R004.1388;19576 R004.1389;22935 R004.1390;23303 R004.1391;22115 R004.1392;24306 R004.1393;25890 R004.1394;26801 R004.1395;25890 R004.1396;26801 R004.1397;30469 R004.1398;30954 R004.1399;25152 R004.1400;25233 R004.1401;28307 R004.1402;28425 R004.1403;28307 R004.1404;28425 R004.1405;31364 R004.1453;31715 R004.1454;32105 R004.1408;32574 R004.1409;32692 R004.1410;32836 R004.1411;32692 R004.1412;32836 R004.1413;32946 R004.1414;33073 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-259515) 16777216, degreeTerms% "06131 1;06135 -1;16769 -1;17308 -1;19416 -2;19576 -2;23227 -1;23303 -1;24189 -1;24306 -1;26559 -2;26801 -2;30907 -1;30954 -1;24595 -1;25233 -1;27602 -2;28425 -2;31673 -1;31715 -1;32539 -1;32574 -1;32758 -2;32836 -2;33004 -1;33073 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06135 R004.1383;16769 R004.1416;17308 R004.1385;19416 R004.1417;19576 R004.1387;19416 R004.1418;19576 R004.1389;23227 R004.1419;23303 R004.1391;24189 R004.1420;24306 R004.1393;26559 R004.1421;26801 R004.1395;26559 R004.1422;26801 R004.1397;30907 R004.1423;30954 R004.1399;24595 R004.1424;25233 R004.1401;27602 R004.1425;28425 R004.1403;27602 R004.1426;28425 R004.1405;31673 R004.1427;31715 R004.1454;32539 R004.1428;32574 R004.1409;32758 R004.1429;32836 R004.1411;32758 R004.1430;32836 R004.1413;33004 R004.1431;33073 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1078315) 33554432, degreeTerms% "06131 1;06134 -1;18396 -1;18655 -1;19416 -1;19576 -1;22689 -1;22935 -1;23227 -1;23303 -1;25751 -1;25890 -1;26559 -1;26801 -1;30431 -1;30469 -1;30907 -1;30954 -1;27441 -1;28307 -1;27602 -1;28425 -1;31330 -1;31364 -1;31673 -1;31715 -1;32626 -1;32692 -1;32758 -1;32836 -1;32888 -1;32946 -1;33004 -1;33073 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06134 R004.1432;18396 R004.1433;18655 R004.1386;19416 R004.1417;19576 R004.1387;22689 R004.1434;22935 R004.1390;23227 R004.1419;23303 R004.1391;25751 R004.1435;25890 R004.1394;26559 R004.1421;26801 R004.1395;30431 R004.1436;30469 R004.1398;30907 R004.1423;30954 R004.1399;27441 R004.1437;28307 R004.1402;27602 R004.1425;28425 R004.1403;31330 R004.1438;31364 R004.1453;31673 R004.1427;31715 R004.1454;32626 R004.1439;32692 R004.1410;32758 R004.1429;32836 R004.1411;32888 R004.1440;32946 R004.1414;33004 R004.1431;33073 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1078315) 33554432, degreeTerms% "06131 1;06134 -1;18396 -1;18655 -1;19416 -1;19576 -1;22689 -1;22935 -1;23227 -1;23303 -1;25751 -1;25890 -1;26559 -1;26801 -1;30431 -1;30469 -1;30907 -1;30954 -1;27441 -1;28307 -1;27602 -1;28425 -1;31330 -1;31364 -1;31673 -1;31715 -1;32626 -1;32692 -1;32758 -1;32836 -1;32888 -1;32946 -1;33004 -1;33073 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-62439) 4194304, degreeTerms% "06131 1;06133 -1;21770 -1;22115 -1;24189 -1;24306 -1;25751 -2;25890 -2;26559 -2;26801 -2;30431 -1;30469 -1;30907 -1;30954 -1;32069 -1;32105 -1;32539 -1;32574 -1;32626 -2;32692 -2;32758 -2;32836 -2;32888 -1;32946 -1;33004 -1;33073 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06133 R004.1383;21770 R004.1441;22115 R004.1392;24189 R004.1420;24306 R004.1393;25751 R004.1435;25890 R004.1394;26559 R004.1421;26801 R004.1395;25751 R004.1442;25890 R004.1396;26559 R004.1422;26801 R004.1397;30431 R004.1436;30469 R004.1398;30907 R004.1423;30954 R004.1399;32069 R004.1452;32105 R004.1408;32539 R004.1428;32574 R004.1409;32626 R004.1439;32692 R004.1410;32758 R004.1429;32836 R004.1411;32626 R004.1444;32692 R004.1412;32758 R004.1430;32836 R004.1413;32888 R004.1440;32946 R004.1414;33004 R004.1431;33073 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06131 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1246021) 67108864, degreeTerms% "06131 1;06132 -1;24173 -1;25152 -1;24595 -1;25233 -1;27441 -2;28307 -2;27602 -2;28425 -2;31330 -1;31364 -1;31673 -1;31715 -1;32069 -1;32105 -1;32539 -1;32574 -1;32626 -2;32692 -2;32758 -2;32836 -2;32888 -1;32946 -1;33004 -1;33073 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06132 R004.1383;24173 R004.1445;25152 R004.1400;24595 R004.1424;25233 R004.1401;27441 R004.1437;28307 R004.1402;27602 R004.1425;28425 R004.1403;27441 R004.1446;28307 R004.1404;27602 R004.1426;28425 R004.1405;31330 R004.1438;31364 R004.1453;31673 R004.1427;31715 R004.1454;32069 R004.1452;32105 R004.1408;32539 R004.1428;32574 R004.1409;32626 R004.1439;32692 R004.1410;32758 R004.1429;32836 R004.1411;32626 R004.1444;32692 R004.1412;32758 R004.1430;32836 R004.1413;32888 R004.1440;32946 R004.1414;33004 R004.1431;33073 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-831435) 67108864, degreeTerms% "06137 1;06142 -1;16538 -1;17309 -1;18657 -2;19577 -2;22937 -1;23304 -1;22129 -1;24308 -1;25892 -2;26803 -2;30470 -1;30955 -1;25142 -1;25228 -1;28296 -2;28418 -2;31358 -1;31708 -1;32106 -1;32575 -1;32693 -2;32837 -2;32947 -1;33074 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06142 R004.1383;16538 R004.1384;17309 R004.1385;18657 R004.1386;19577 R004.1387;18657 R004.1388;19577 R004.1389;22937 R004.1390;23304 R004.1391;22129 R004.1392;24308 R004.1393;25892 R004.1394;26803 R004.1395;25892 R004.1396;26803 R004.1397;30470 R004.1398;30955 R004.1399;25142 R004.1400;25228 R004.1401;28296 R004.1402;28418 R004.1403;28296 R004.1404;28418 R004.1405;31358 R004.1406;31708 R004.1407;32106 R004.1408;32575 R004.1409;32693 R004.1410;32837 R004.1411;32693 R004.1412;32837 R004.1413;32947 R004.1414;33074 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-836015) 33554432, degreeTerms% "06137 1;06141 -1;16770 -1;17309 -1;19417 -2;19577 -2;23228 -1;23304 -1;24190 -1;24308 -1;26561 -2;26803 -2;30908 -1;30955 -1;24589 -1;25228 -1;27595 -2;28418 -2;31659 -1;31708 -1;32540 -1;32575 -1;32759 -2;32837 -2;33005 -1;33074 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06141 R004.1383;16770 R004.1416;17309 R004.1385;19417 R004.1417;19577 R004.1387;19417 R004.1418;19577 R004.1389;23228 R004.1419;23304 R004.1391;24190 R004.1420;24308 R004.1393;26561 R004.1421;26803 R004.1395;26561 R004.1422;26803 R004.1397;30908 R004.1423;30955 R004.1399;24589 R004.1424;25228 R004.1401;27595 R004.1425;28418 R004.1403;27595 R004.1426;28418 R004.1405;31659 R004.1427;31708 R004.1407;32540 R004.1428;32575 R004.1409;32759 R004.1429;32837 R004.1411;32759 R004.1430;32837 R004.1413;33005 R004.1431;33074 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1564455) 67108864, degreeTerms% "06137 1;06140 -1;18400 -1;18657 -1;19417 -1;19577 -1;22691 -1;22937 -1;23228 -1;23304 -1;25755 -1;25892 -1;26561 -1;26803 -1;30432 -1;30470 -1;30908 -1;30955 -1;27435 -1;28296 -1;27595 -1;28418 -1;31318 -1;31358 -1;31659 -1;31708 -1;32627 -1;32693 -1;32759 -1;32837 -1;32889 -1;32947 -1;33005 -1;33074 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06140 R004.1432;18400 R004.1433;18657 R004.1386;19417 R004.1417;19577 R004.1387;22691 R004.1434;22937 R004.1390;23228 R004.1419;23304 R004.1391;25755 R004.1435;25892 R004.1394;26561 R004.1421;26803 R004.1395;30432 R004.1436;30470 R004.1398;30908 R004.1423;30955 R004.1399;27435 R004.1437;28296 R004.1402;27595 R004.1425;28418 R004.1403;31318 R004.1438;31358 R004.1406;31659 R004.1427;31708 R004.1407;32627 R004.1439;32693 R004.1410;32759 R004.1429;32837 R004.1411;32889 R004.1440;32947 R004.1414;33005 R004.1431;33074 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (1564455) 67108864, degreeTerms% "06137 1;06140 -1;18400 -1;18657 -1;19417 -1;19577 -1;22691 -1;22937 -1;23228 -1;23304 -1;25755 -1;25892 -1;26561 -1;26803 -1;30432 -1;30470 -1;30908 -1;30955 -1;27435 -1;28296 -1;27595 -1;28418 -1;31318 -1;31358 -1;31659 -1;31708 -1;32627 -1;32693 -1;32759 -1;32837 -1;32889 -1;32947 -1;33005 -1;33074 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4764507) 67108864, degreeTerms% "06137 1;06139 -1;21777 -1;22129 -1;24190 -1;24308 -1;25755 -2;25892 -2;26561 -2;26803 -2;30432 -1;30470 -1;30908 -1;30955 -1;32070 -1;32106 -1;32540 -1;32575 -1;32627 -2;32693 -2;32759 -2;32837 -2;32889 -1;32947 -1;33005 -1;33074 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06139 R004.1383;21777 R004.1441;22129 R004.1392;24190 R004.1420;24308 R004.1393;25755 R004.1435;25892 R004.1394;26561 R004.1421;26803 R004.1395;25755 R004.1442;25892 R004.1396;26561 R004.1422;26803 R004.1397;30432 R004.1436;30470 R004.1398;30908 R004.1423;30955 R004.1399;32070 R004.1443;32106 R004.1408;32540 R004.1428;32575 R004.1409;32627 R004.1439;32693 R004.1410;32759 R004.1429;32837 R004.1411;32627 R004.1444;32693 R004.1412;32759 R004.1430;32837 R004.1413;32889 R004.1440;32947 R004.1414;33005 R004.1431;33074 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06137 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (100363) 4194304, degreeTerms% "06137 1;06138 -1;24146 -1;25142 -1;24589 -1;25228 -1;27435 -2;28296 -2;27595 -2;28418 -2;31318 -1;31358 -1;31659 -1;31708 -1;32070 -1;32106 -1;32540 -1;32575 -1;32627 -2;32693 -2;32759 -2;32837 -2;32889 -1;32947 -1;33005 -1;33074 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06138 R004.1383;24146 R004.1445;25142 R004.1400;24589 R004.1424;25228 R004.1401;27435 R004.1437;28296 R004.1402;27595 R004.1425;28418 R004.1403;27435 R004.1446;28296 R004.1404;27595 R004.1426;28418 R004.1405;31318 R004.1438;31358 R004.1406;31659 R004.1427;31708 R004.1407;32070 R004.1443;32106 R004.1408;32540 R004.1428;32575 R004.1409;32627 R004.1439;32693 R004.1410;32759 R004.1429;32837 R004.1411;32627 R004.1444;32693 R004.1412;32759 R004.1430;32837 R004.1413;32889 R004.1440;32947 R004.1414;33005 R004.1431;33074 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (123343) 67108864, degreeTerms% "06143 1;06149 -1;16540 -1;17310 -1;18658 -1;19578 -1;18659 -1;19580 -1;22938 -1;23306 -1;22132 -1;24309 -1;25893 -1;26804 -1;25895 -1;26807 -1;30471 -1;30957 -1;25145 -1;25206 -1;28291 -1;28383 -1;28298 -1;28400 -1;31360 -1;31711 -1;32109 -1;32577 -1;32694 -1;32838 -1;32695 -1;32839 -1;32948 -1;33075 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06149 R004.1383;16540 R004.1384;17310 R004.1385;18658 R004.1386;19578 R004.1387;18659 R004.1388;19580 R004.1389;22938 R004.1390;23306 R004.1391;22132 R004.1392;24309 R004.1393;25893 R004.1394;26804 R004.1395;25895 R004.1396;26807 R004.1397;30471 R004.1398;30957 R004.1399;25145 R004.1400;25206 R004.1401;28291 R004.1448;28383 R004.1403;28298 R004.1404;28400 R004.1405;31360 R004.1406;31711 R004.1407;32109 R004.1408;32577 R004.1409;32694 R004.1410;32838 R004.1411;32695 R004.1412;32839 R004.1413;32948 R004.1414;33075 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-353989) 67108864, degreeTerms% "06143 1;06148 -1;16756 -1;17310 -1;19418 -1;19578 -1;19419 -1;19580 -1;23229 -1;23306 -1;24192 -1;24309 -1;26562 -1;26804 -1;26565 -1;26807 -1;30910 -1;30957 -1;24574 -1;25206 -1;27569 -1;28383 -1;27584 -1;28400 -1;31662 -1;31711 -1;32542 -1;32577 -1;32760 -1;32838 -1;32761 -1;32839 -1;33006 -1;33075 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06148 R004.1383;16756 R004.1416;17310 R004.1385;19418 R004.1417;19578 R004.1387;19419 R004.1418;19580 R004.1389;23229 R004.1419;23306 R004.1391;24192 R004.1420;24309 R004.1393;26562 R004.1421;26804 R004.1395;26565 R004.1422;26807 R004.1397;30910 R004.1423;30957 R004.1399;24574 R004.1424;25206 R004.1401;27569 R004.1425;28383 R004.1403;27584 R004.1426;28400 R004.1405;31662 R004.1427;31711 R004.1407;32542 R004.1428;32577 R004.1409;32760 R004.1429;32838 R004.1411;32761 R004.1430;32839 R004.1413;33006 R004.1431;33075 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-11505) 8388608, degreeTerms% "06143 1;06147 -1;18391 -1;18658 -1;19418 -1;19578 -1;22692 -1;22938 -1;23229 -1;23306 -1;25756 -1;25893 -1;26562 -1;26804 -1;30433 -1;30471 -1;30910 -1;30957 -1;27425 -1;28291 -1;27569 -1;28383 -1;31320 -1;31360 -1;31662 -1;31711 -1;32628 -1;32694 -1;32760 -1;32838 -1;32890 -1;32948 -1;33006 -1;33075 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06147 R004.1383;18391 R004.1455;18658 R004.1386;19418 R004.1417;19578 R004.1387;22692 R004.1434;22938 R004.1390;23229 R004.1419;23306 R004.1391;25756 R004.1435;25893 R004.1394;26562 R004.1421;26804 R004.1395;30433 R004.1436;30471 R004.1398;30910 R004.1423;30957 R004.1399;27425 R004.1456;28291 R004.1448;27569 R004.1425;28383 R004.1403;31320 R004.1438;31360 R004.1406;31662 R004.1427;31711 R004.1407;32628 R004.1439;32694 R004.1410;32760 R004.1429;32838 R004.1411;32890 R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (51643) 4194304, degreeTerms% "06143 1;06146 -1;18402 -1;18659 -1;19419 -1;19580 -1;22692 -1;22938 -1;23229 -1;23306 -1;25760 -1;25895 -1;26565 -1;26807 -1;30433 -1;30471 -1;30910 -1;30957 -1;27430 -1;28298 -1;27584 -1;28400 -1;31320 -1;31360 -1;31662 -1;31711 -1;32629 -1;32695 -1;32761 -1;32839 -1;32890 -1;32948 -1;33006 -1;33075 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06146 R004.1383;18402 R004.1450;18659 R004.1388;19419 R004.1418;19580 R004.1389;22692 R004.1434;22938 R004.1390;23229 R004.1419;23306 R004.1391;25760 R004.1442;25895 R004.1396;26565 R004.1422;26807 R004.1397;30433 R004.1436;30471 R004.1398;30910 R004.1423;30957 R004.1399;27430 R004.1446;28298 R004.1404;27584 R004.1426;28400 R004.1405;31320 R004.1438;31360 R004.1406;31662 R004.1427;31711 R004.1407;32629 R004.1444;32695 R004.1412;32761 R004.1430;32839 R004.1413;32890 R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (633323) 33554432, degreeTerms% "06143 1;06145 -1;21779 -1;22132 -1;24192 -1;24309 -1;25756 -1;25893 -1;26562 -1;26804 -1;25760 -1;25895 -1;26565 -1;26807 -1;30433 -1;30471 -1;30910 -1;30957 -1;32073 -1;32109 -1;32542 -1;32577 -1;32628 -1;32694 -1;32760 -1;32838 -1;32629 -1;32695 -1;32761 -1;32839 -1;32890 -1;32948 -1;33006 -1;33075 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06145 R004.1383;21779 R004.1441;22132 R004.1392;24192 R004.1420;24309 R004.1393;25756 R004.1435;25893 R004.1394;26562 R004.1421;26804 R004.1395;25760 R004.1442;25895 R004.1396;26565 R004.1422;26807 R004.1397;30433 R004.1436;30471 R004.1398;30910 R004.1423;30957 R004.1399;32073 R004.1443;32109 R004.1408;32542 R004.1428;32577 R004.1409;32628 R004.1439;32694 R004.1410;32760 R004.1429;32838 R004.1411;32629 R004.1444;32695 R004.1412;32761 R004.1430;32839 R004.1413;32890 R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06143 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-63019) 16777216, degreeTerms% "06143 1;06144 -1;24149 -1;25145 -1;24574 -1;25206 -1;27425 -1;28291 -1;27569 -1;28383 -1;27430 -1;28298 -1;27584 -1;28400 -1;31320 -1;31360 -1;31662 -1;31711 -1;32073 -1;32109 -1;32542 -1;32577 -1;32628 -1;32694 -1;32760 -1;32838 -1;32629 -1;32695 -1;32761 -1;32839 -1;32890 -1;32948 -1;33006 -1;33075 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06144 R004.1383;24149 R004.1445;25145 R004.1400;24574 R004.1424;25206 R004.1401;27425 R004.1456;28291 R004.1448;27569 R004.1425;28383 R004.1403;27430 R004.1446;28298 R004.1404;27584 R004.1426;28400 R004.1405;31320 R004.1438;31360 R004.1406;31662 R004.1427;31711 R004.1407;32073 R004.1443;32109 R004.1408;32542 R004.1428;32577 R004.1409;32628 R004.1439;32694 R004.1410;32760 R004.1429;32838 R004.1411;32629 R004.1444;32695 R004.1412;32761 R004.1430;32839 R004.1413;32890 R004.1440;32948 R004.1414;33006 R004.1431;33075 R004.1415"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-535853) 16777216, degreeTerms% "06150 1;06155 -1;16541 -1;17311 -1;18660 -2;19581 -2;22939 -1;23307 -1;22130 -1;24310 -1;25894 -2;26806 -2;30472 -1;30958 -1;25146 -1;25219 -1;28299 -2;28407 -2;31361 -1;31712 -1;32110 -1;32578 -1;32696 -2;32840 -2;32949 -1;33076 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06155 R004.1383;16541 R004.1384;17311 R004.1385;18660 R004.1386;19581 R004.1387;18660 R004.1388;19581 R004.1389;22939 R004.1390;23307 R004.1391;22130 R004.1392;24310 R004.1393;25894 R004.1394;26806 R004.1395;25894 R004.1396;26806 R004.1397;30472 R004.1398;30958 R004.1399;25146 R004.1400;25219 R004.1401;28299 R004.1402;28407 R004.1403;28299 R004.1404;28407 R004.1405;31361 R004.1406;31712 R004.1407;32110 R004.1408;32578 R004.1409;32696 R004.1410;32840 R004.1411;32696 R004.1412;32840 R004.1413;32949 R004.1414;33076 R004.1415"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-452715) 16777216, degreeTerms% "06150 1;06154 -1;16761 -1;17311 -1;19420 -2;19581 -2;23230 -1;23307 -1;24191 -1;24310 -1;26564 -2;26806 -2;30911 -1;30958 -1;24585 -1;25219 -1;27590 -2;28407 -2;31663 -1;31712 -1;32543 -1;32578 -1;32762 -2;32840 -2;33007 -1;33076 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06154 R004.1383;16761 R004.1416;17311 R004.1385;19420 R004.1417;19581 R004.1387;19420 R004.1418;19581 R004.1389;23230 R004.1419;23307 R004.1391;24191 R004.1420;24310 R004.1393;26564 R004.1421;26806 R004.1395;26564 R004.1422;26806 R004.1397;30911 R004.1423;30958 R004.1399;24585 R004.1424;25219 R004.1401;27590 R004.1425;28407 R004.1403;27590 R004.1426;28407 R004.1405;31663 R004.1427;31712 R004.1407;32543 R004.1428;32578 R004.1409;32762 R004.1429;32840 R004.1411;32762 R004.1430;32840 R004.1413;33007 R004.1431;33076 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (378383) 33554432, degreeTerms% "06150 1;06153 -1;18403 -1;18660 -1;19420 -1;19581 -1;22693 -1;22939 -1;23230 -1;23307 -1;25759 -1;25894 -1;26564 -1;26806 -1;30434 -1;30472 -1;30911 -1;30958 -1;27432 -1;28299 -1;27590 -1;28407 -1;31321 -1;31361 -1;31663 -1;31712 -1;32630 -1;32696 -1;32762 -1;32840 -1;32891 -1;32949 -1;33007 -1;33076 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06153 R004.1432;18403 R004.1433;18660 R004.1386;19420 R004.1417;19581 R004.1387;22693 R004.1434;22939 R004.1390;23230 R004.1419;23307 R004.1391;25759 R004.1435;25894 R004.1394;26564 R004.1421;26806 R004.1395;30434 R004.1436;30472 R004.1398;30911 R004.1423;30958 R004.1399;27432 R004.1456;28299 R004.1402;27590 R004.1425;28407 R004.1403;31321 R004.1438;31361 R004.1406;31663 R004.1427;31712 R004.1407;32630 R004.1439;32696 R004.1410;32762 R004.1429;32840 R004.1411;32891 R004.1440;32949 R004.1414;33007 R004.1431;33076 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (378383) 33554432, degreeTerms% "06150 1;06153 -1;18403 -1;18660 -1;19420 -1;19581 -1;22693 -1;22939 -1;23230 -1;23307 -1;25759 -1;25894 -1;26564 -1;26806 -1;30434 -1;30472 -1;30911 -1;30958 -1;27432 -1;28299 -1;27590 -1;28407 -1;31321 -1;31361 -1;31663 -1;31712 -1;32630 -1;32696 -1;32762 -1;32840 -1;32891 -1;32949 -1;33007 -1;33076 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (95995) 67108864, degreeTerms% "06150 1;06152 -1;21774 -1;22130 -1;24191 -1;24310 -1;25759 -2;25894 -2;26564 -2;26806 -2;30434 -1;30472 -1;30911 -1;30958 -1;32060 -1;32110 -1;32543 -1;32578 -1;32630 -2;32696 -2;32762 -2;32840 -2;32891 -1;32949 -1;33007 -1;33076 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06152 R004.1383;21774 R004.1457;22130 R004.1392;24191 R004.1420;24310 R004.1393;25759 R004.1435;25894 R004.1394;26564 R004.1421;26806 R004.1395;25759 R004.1442;25894 R004.1396;26564 R004.1422;26806 R004.1397;30434 R004.1436;30472 R004.1398;30911 R004.1423;30958 R004.1399;32060 R004.1452;32110 R004.1408;32543 R004.1428;32578 R004.1409;32630 R004.1439;32696 R004.1410;32762 R004.1429;32840 R004.1411;32630 R004.1444;32696 R004.1412;32762 R004.1430;32840 R004.1413;32891 R004.1440;32949 R004.1414;33007 R004.1431;33076 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06150 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2797547) 67108864, degreeTerms% "06150 1;06151 -1;24150 -1;25146 -1;24585 -1;25219 -1;27432 -2;28299 -2;27590 -2;28407 -2;31321 -1;31361 -1;31663 -1;31712 -1;32060 -1;32110 -1;32543 -1;32578 -1;32630 -2;32696 -2;32762 -2;32840 -2;32891 -1;32949 -1;33007 -1;33076 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06151 R004.1383;24150 R004.1445;25146 R004.1400;24585 R004.1424;25219 R004.1401;27432 R004.1456;28299 R004.1402;27590 R004.1425;28407 R004.1403;27432 R004.1458;28299 R004.1404;27590 R004.1426;28407 R004.1405;31321 R004.1438;31361 R004.1406;31663 R004.1427;31712 R004.1407;32060 R004.1452;32110 R004.1408;32543 R004.1428;32578 R004.1409;32630 R004.1439;32696 R004.1410;32762 R004.1429;32840 R004.1411;32630 R004.1444;32696 R004.1412;32762 R004.1430;32840 R004.1413;32891 R004.1440;32949 R004.1414;33007 R004.1431;33076 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1526145) 33554432, degreeTerms% "06156 1;06161 -1;16542 -1;17312 -1;18661 -2;19583 -2;22940 -1;23309 -1;22133 -1;24311 -1;25897 -2;26809 -2;30473 -1;30959 -1;25148 -1;25230 -1;28302 -2;28421 -2;31364 -1;31715 -1;32111 -1;32579 -1;32697 -2;32841 -2;32950 -1;33077 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06161 R004.1383;16542 R004.1384;17312 R004.1385;18661 R004.1386;19583 R004.1387;18661 R004.1388;19583 R004.1389;22940 R004.1390;23309 R004.1391;22133 R004.1392;24311 R004.1393;25897 R004.1394;26809 R004.1395;25897 R004.1396;26809 R004.1397;30473 R004.1398;30959 R004.1399;25148 R004.1400;25230 R004.1401;28302 R004.1402;28421 R004.1403;28302 R004.1404;28421 R004.1405;31364 R004.1406;31715 R004.1407;32111 R004.1408;32579 R004.1409;32697 R004.1410;32841 R004.1411;32697 R004.1412;32841 R004.1413;32950 R004.1414;33077 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-883297) 33554432, degreeTerms% "06156 1;06160 -1;16771 -1;17312 -1;19421 -2;19583 -2;23231 -1;23309 -1;24195 -1;24311 -1;26567 -2;26809 -2;30914 -1;30959 -1;24592 -1;25230 -1;27598 -2;28421 -2;31666 -1;31715 -1;32544 -1;32579 -1;32763 -2;32841 -2;33008 -1;33077 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06160 R004.1383;16771 R004.1416;17312 R004.1385;19421 R004.1417;19583 R004.1387;19421 R004.1418;19583 R004.1389;23231 R004.1419;23309 R004.1391;24195 R004.1420;24311 R004.1393;26567 R004.1421;26809 R004.1395;26567 R004.1422;26809 R004.1397;30914 R004.1423;30959 R004.1399;24592 R004.1424;25230 R004.1401;27598 R004.1425;28421 R004.1403;27598 R004.1426;28421 R004.1405;31666 R004.1427;31715 R004.1407;32544 R004.1428;32579 R004.1409;32763 R004.1429;32841 R004.1411;32763 R004.1430;32841 R004.1413;33008 R004.1431;33077 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-507163) 67108864, degreeTerms% "06156 1;06159 -1;18397 -1;18661 -1;19421 -1;19583 -1;22694 -1;22940 -1;23231 -1;23309 -1;25758 -1;25897 -1;26567 -1;26809 -1;30437 -1;30473 -1;30914 -1;30959 -1;27438 -1;28302 -1;27598 -1;28421 -1;31324 -1;31364 -1;31666 -1;31715 -1;32631 -1;32697 -1;32763 -1;32841 -1;32892 -1;32950 -1;33008 -1;33077 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06159 R004.1432;18397 R004.1455;18661 R004.1386;19421 R004.1417;19583 R004.1387;22694 R004.1434;22940 R004.1390;23231 R004.1419;23309 R004.1391;25758 R004.1435;25897 R004.1394;26567 R004.1421;26809 R004.1395;30437 R004.1436;30473 R004.1398;30914 R004.1423;30959 R004.1399;27438 R004.1437;28302 R004.1402;27598 R004.1425;28421 R004.1403;31324 R004.1438;31364 R004.1406;31666 R004.1427;31715 R004.1407;32631 R004.1439;32697 R004.1410;32763 R004.1429;32841 R004.1411;32892 R004.1440;32950 R004.1414;33008 R004.1431;33077 R004.1415"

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-507163) 67108864, degreeTerms% "06156 1;06159 -1;18397 -1;18661 -1;19421 -1;19583 -1;22694 -1;22940 -1;23231 -1;23309 -1;25758 -1;25897 -1;26567 -1;26809 -1;30437 -1;30473 -1;30914 -1;30959 -1;27438 -1;28302 -1;27598 -1;28421 -1;31324 -1;31364 -1;31666 -1;31715 -1;32631 -1;32697 -1;32763 -1;32841 -1;32892 -1;32950 -1;33008 -1;33077 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-156839) 67108864, degreeTerms% "06156 1;06158 -1;21780 -1;22133 -1;24195 -1;24311 -1;25758 -2;25897 -2;26567 -2;26809 -2;30437 -1;30473 -1;30914 -1;30959 -1;32074 -1;32111 -1;32544 -1;32579 -1;32631 -2;32697 -2;32763 -2;32841 -2;32892 -1;32950 -1;33008 -1;33077 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06158 R004.1383;21780 R004.1441;22133 R004.1392;24195 R004.1420;24311 R004.1393;25758 R004.1435;25897 R004.1394;26567 R004.1421;26809 R004.1395;25758 R004.1442;25897 R004.1396;26567 R004.1422;26809 R004.1397;30437 R004.1436;30473 R004.1398;30914 R004.1423;30959 R004.1399;32074 R004.1443;32111 R004.1408;32544 R004.1428;32579 R004.1409;32631 R004.1439;32697 R004.1410;32763 R004.1429;32841 R004.1411;32631 R004.1444;32697 R004.1412;32763 R004.1430;32841 R004.1413;32892 R004.1440;32950 R004.1414;33008 R004.1431;33077 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06156 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (742979) 67108864, degreeTerms% "06156 1;06157 -1;24152 -1;25148 -1;24592 -1;25230 -1;27438 -2;28302 -2;27598 -2;28421 -2;31324 -1;31364 -1;31666 -1;31715 -1;32074 -1;32111 -1;32544 -1;32579 -1;32631 -2;32697 -2;32763 -2;32841 -2;32892 -1;32950 -1;33008 -1;33077 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06157 R004.1383;24152 R004.1445;25148 R004.1400;24592 R004.1424;25230 R004.1401;27438 R004.1437;28302 R004.1402;27598 R004.1425;28421 R004.1403;27438 R004.1446;28302 R004.1404;27598 R004.1426;28421 R004.1405;31324 R004.1438;31364 R004.1406;31666 R004.1427;31715 R004.1407;32074 R004.1443;32111 R004.1408;32544 R004.1428;32579 R004.1409;32631 R004.1439;32697 R004.1410;32763 R004.1429;32841 R004.1411;32631 R004.1444;32697 R004.1412;32763 R004.1430;32841 R004.1413;32892 R004.1440;32950 R004.1414;33008 R004.1431;33077 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1465389) 67108864, degreeTerms% "02423 1;02425 -1;06168 -1;07329 -1;09616 -1;10055 -1;09671 -1;10143 -1;12879 -1;13238 -1;12338 -1;12447 -1;12832 -1;13141 -1;12931 -1;13290 -1;14493 -1;14554 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02425 P003.1073;06168 P003.1106;07329 P003.1078;09616 P003.1092;10055 P003.1079;12338 P003.1100;12447 R004.1459;12832 P003.1093;13141 P003.1081;09671 P003.1104;10143 P003.1086;12879 P003.1096;13238 P003.1087;12931 P003.1102;13290 P003.1088;14493 P003.1097;14554 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-47295) 33554432, degreeTerms% "02423 1;02433 -1;04855 -1;07329 -1;07299 -1;10055 -1;07359 -1;10143 -1;12472 -1;13238 -1;07326 -1;12447 -1;10053 -1;13141 -1;10139 -1;13290 -1;13234 -1;14554 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02433 P003.1073;04855 P003.1074;07299 P003.1075;07326 R004.1460;10053 P003.1077;07329 P003.1078;10055 P003.1079;12447 R004.1459;13141 P003.1081;07359 P003.1082;12472 P003.1083;10139 P003.1084;13234 P003.1085;10143 P003.1086;13238 P003.1087;13290 P003.1088;14554 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-618299) 33554432, degreeTerms% "02423 1;02429 -1;06072 -1;09616 -1;07299 -1;10055 -1;12373 -1;12879 -1;12472 -1;13238 -1;09614 -1;12832 -1;10053 -1;13141 -1;12875 -1;14493 -1;13234 -1;14554 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02429 P003.1073;06072 P003.1090;07299 P003.1075;09614 P003.1091;10053 P003.1077;09616 P003.1092;10055 P003.1079;12832 P003.1093;13141 P003.1081;12373 P003.1094;12472 P003.1083;12875 P003.1095;13234 P003.1085;12879 P003.1096;13238 P003.1087;14493 P003.1097;14554 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-84023) 67108864, degreeTerms% "02423 1;02424 -1;06192 -1;09671 -1;07359 -1;10143 -1;12373 -1;12879 -1;12472 -1;13238 -1;09667 -1;12931 -1;10139 -1;13290 -1;12875 -1;14493 -1;13234 -1;14554 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02424 P003.1073;06192 P003.1103;07359 P003.1082;12373 P003.1094;12472 P003.1083;09667 P003.1101;10139 P003.1084;12875 P003.1095;13234 P003.1085;09671 P003.1104;10143 P003.1086;12879 P003.1096;13238 P003.1087;12931 P003.1102;13290 P003.1088;14493 P003.1097;14554 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02423 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3045205) 67108864, degreeTerms% "02423 1;02426 -1;06164 -1;12338 -1;07326 -1;12447 -1;09614 -1;12832 -1;10053 -1;13141 -1;09667 -1;12931 -1;10139 -1;13290 -1;12875 -1;14493 -1;13234 -1;14554 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02426 P003.1073;06164 P003.1099;07326 R004.1460;09614 P003.1091;10053 P003.1077;12338 P003.1100;12447 R004.1459;12832 P003.1093;13141 P003.1081;09667 P003.1101;10139 P003.1084;12875 P003.1095;13234 P003.1085;12931 P003.1102;13290 P003.1088;14493 P003.1097;14554 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-7775) 4194304, degreeTerms% "06162 1;06168 -1;16543 -1;17313 -1;18663 -1;19584 -1;18668 -1;19595 -1;22942 -1;23315 -1;22141 -1;24313 -1;25899 -1;26811 -1;25910 -1;26829 -1;30474 -1;30964 -1;25142 -1;25201 -1;28287 -1;28378 -1;28296 -1;28397 -1;31365 -1;31720 -1;32121 -1;32580 -1;32698 -1;32842 -1;32702 -1;32846 -1;32951 -1;33078 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06168 R004.1383;16543 R004.1384;17313 R004.1385;18663 R004.1386;19584 R004.1387;18668 R004.1388;19595 R004.1389;22942 R004.1390;23315 R004.1391;22141 R004.1392;24313 R004.1393;25899 R004.1394;26811 R004.1395;25910 R004.1396;26829 R004.1397;30474 R004.1398;30964 R004.1399;25142 R004.1447;25201 R004.1401;28287 R004.1448;28378 R004.1403;28296 R004.1449;28397 R004.1405;31365 R004.1406;31720 R004.1407;32121 R004.1408;32580 R004.1409;32698 R004.1410;32842 R004.1411;32702 R004.1412;32846 R004.1413;32951 R004.1414;33078 R004.1415"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows06960
end
