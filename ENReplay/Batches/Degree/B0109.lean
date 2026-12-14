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
namespace EN.Certificate.ReplayDegreeRows.Rows06976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (354797) 33554432, degreeTerms% "06162 1;06167 -1;16751 -1;17313 -1;19422 -1;19584 -1;19426 -1;19595 -1;23232 -1;23315 -1;24201 -1;24313 -1;26569 -1;26811 -1;26587 -1;26829 -1;30921 -1;30964 -1;24570 -1;25201 -1;27565 -1;28378 -1;27582 -1;28397 -1;31680 -1;31720 -1;32545 -1;32580 -1;32764 -1;32842 -1;32768 -1;32846 -1;33009 -1;33078 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06167 R004.1383;16751 R004.1416;17313 R004.1385;19422 R004.1417;19584 R004.1387;19426 R004.1418;19595 R004.1389;23232 R004.1419;23315 R004.1391;24201 R004.1420;24313 R004.1393;26569 R004.1421;26811 R004.1395;26587 R004.1422;26829 R004.1397;30921 R004.1423;30964 R004.1399;24570 R004.1424;25201 R004.1401;27565 R004.1425;28378 R004.1403;27582 R004.1426;28397 R004.1405;31680 R004.1427;31720 R004.1407;32545 R004.1428;32580 R004.1409;32764 R004.1429;32842 R004.1411;32768 R004.1430;32846 R004.1413;33009 R004.1431;33078 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2272361) 67108864, degreeTerms% "06162 1;06166 -1;18386 -1;18663 -1;19422 -1;19584 -1;22696 -1;22942 -1;23232 -1;23315 -1;25762 -1;25899 -1;26569 -1;26811 -1;30438 -1;30474 -1;30921 -1;30964 -1;27419 -1;28287 -1;27565 -1;28378 -1;31331 -1;31365 -1;31680 -1;31720 -1;32632 -1;32698 -1;32764 -1;32842 -1;32893 -1;32951 -1;33009 -1;33078 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06166 R004.1383;18386 R004.1455;18663 R004.1386;19422 R004.1417;19584 R004.1387;22696 R004.1434;22942 R004.1390;23232 R004.1419;23315 R004.1391;25762 R004.1435;25899 R004.1394;26569 R004.1421;26811 R004.1395;30438 R004.1436;30474 R004.1398;30921 R004.1423;30964 R004.1399;27419 R004.1456;28287 R004.1448;27565 R004.1425;28378 R004.1403;31331 R004.1438;31365 R004.1406;31680 R004.1427;31720 R004.1407;32632 R004.1439;32698 R004.1410;32764 R004.1429;32842 R004.1411;32893 R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-283955) 67108864, degreeTerms% "06162 1;06165 -1;18404 -1;18668 -1;19426 -1;19595 -1;22696 -1;22942 -1;23232 -1;23315 -1;25780 -1;25910 -1;26587 -1;26829 -1;30438 -1;30474 -1;30921 -1;30964 -1;27428 -1;28296 -1;27582 -1;28397 -1;31331 -1;31365 -1;31680 -1;31720 -1;32636 -1;32702 -1;32768 -1;32846 -1;32893 -1;32951 -1;33009 -1;33078 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06165 R004.1383;18404 R004.1450;18668 R004.1388;19426 R004.1418;19595 R004.1389;22696 R004.1434;22942 R004.1390;23232 R004.1419;23315 R004.1391;25780 R004.1442;25910 R004.1396;26587 R004.1422;26829 R004.1397;30438 R004.1436;30474 R004.1398;30921 R004.1423;30964 R004.1399;27428 R004.1446;28296 R004.1449;27582 R004.1426;28397 R004.1405;31331 R004.1438;31365 R004.1406;31680 R004.1427;31720 R004.1407;32636 R004.1444;32702 R004.1412;32768 R004.1430;32846 R004.1413;32893 R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-279605) 4194304, degreeTerms% "06162 1;06164 -1;21781 -1;22141 -1;24201 -1;24313 -1;25762 -1;25899 -1;26569 -1;26811 -1;25780 -1;25910 -1;26587 -1;26829 -1;30438 -1;30474 -1;30921 -1;30964 -1;32078 -1;32121 -1;32545 -1;32580 -1;32632 -1;32698 -1;32764 -1;32842 -1;32636 -1;32702 -1;32768 -1;32846 -1;32893 -1;32951 -1;33009 -1;33078 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06164 R004.1383;21781 R004.1441;22141 R004.1392;24201 R004.1420;24313 R004.1393;25762 R004.1435;25899 R004.1394;26569 R004.1421;26811 R004.1395;25780 R004.1442;25910 R004.1396;26587 R004.1422;26829 R004.1397;30438 R004.1436;30474 R004.1398;30921 R004.1423;30964 R004.1399;32078 R004.1452;32121 R004.1408;32545 R004.1428;32580 R004.1409;32632 R004.1439;32698 R004.1410;32764 R004.1429;32842 R004.1411;32636 R004.1444;32702 R004.1412;32768 R004.1430;32846 R004.1413;32893 R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06162 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-343181) 16777216, degreeTerms% "06162 1;06163 -1;24164 -1;25142 -1;24570 -1;25201 -1;27419 -1;28287 -1;27565 -1;28378 -1;27428 -1;28296 -1;27582 -1;28397 -1;31331 -1;31365 -1;31680 -1;31720 -1;32078 -1;32121 -1;32545 -1;32580 -1;32632 -1;32698 -1;32764 -1;32842 -1;32636 -1;32702 -1;32768 -1;32846 -1;32893 -1;32951 -1;33009 -1;33078 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06163 R004.1383;24164 R004.1445;25142 R004.1447;24570 R004.1424;25201 R004.1401;27419 R004.1456;28287 R004.1448;27565 R004.1425;28378 R004.1403;27428 R004.1446;28296 R004.1449;27582 R004.1426;28397 R004.1405;31331 R004.1438;31365 R004.1406;31680 R004.1427;31720 R004.1407;32078 R004.1452;32121 R004.1408;32545 R004.1428;32580 R004.1409;32632 R004.1439;32698 R004.1410;32764 R004.1429;32842 R004.1411;32636 R004.1444;32702 R004.1412;32768 R004.1430;32846 R004.1413;32893 R004.1440;32951 R004.1414;33009 R004.1431;33078 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2900637) 33554432, degreeTerms% "02452 1;02454 -1;06174 -1;07334 -1;09635 -2;10081 -2;12885 -1;13244 -1;12351 -1;12458 -1;12845 -2;13160 -2;14504 -1;14565 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02454 P003.1073;06174 P003.1106;07334 P003.1078;09635 P003.1092;10081 P003.1079;12351 P003.1100;12458 R004.1459;12845 P003.1093;13160 P003.1081;09635 R004.1451;10081 P003.1108;12885 P003.1096;13244 P003.1087;12845 P003.1102;13160 P003.1088;14504 P003.1097;14565 P003.1089"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1354743) 67108864, degreeTerms% "02452 1;02459 -1;04866 -1;07334 -1;07311 -2;10081 -2;12477 -1;13244 -1;07332 -1;12458 -1;10079 -2;13160 -2;13241 -1;14565 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02459 P003.1073;04866 P003.1074;07311 P003.1075;07332 R004.1460;10079 P003.1077;07334 P003.1078;10081 P003.1079;12458 R004.1459;13160 P003.1081;07311 P003.1082;12477 P003.1083;10079 P003.1107;13241 P003.1085;10081 P003.1108;13244 P003.1087;13160 P003.1088;14565 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-144639) 33554432, degreeTerms% "02452 1;02453 -1;06097 -1;09635 -1;07311 -1;10081 -1;12379 -1;12885 -1;12477 -1;13244 -1;09633 -1;12845 -1;10079 -1;13160 -1;12882 -1;14504 -1;13241 -1;14565 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02453 P003.1109;06097 P003.1090;07311 P003.1075;09633 P003.1091;10079 P003.1077;09635 P003.1092;10081 P003.1079;12845 P003.1093;13160 P003.1081;12379 P003.1094;12477 P003.1083;12882 P003.1095;13241 P003.1085;12885 P003.1096;13244 P003.1087;14504 P003.1097;14565 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-144639) 33554432, degreeTerms% "02452 1;02453 -1;06097 -1;09635 -1;07311 -1;10081 -1;12379 -1;12885 -1;12477 -1;13244 -1;09633 -1;12845 -1;10079 -1;13160 -1;12882 -1;14504 -1;13241 -1;14565 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02452 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5769323) 67108864, degreeTerms% "02452 1;02455 -1;06171 -1;12351 -1;07332 -1;12458 -1;09633 -2;12845 -2;10079 -2;13160 -2;12882 -1;14504 -1;13241 -1;14565 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02455 P003.1073;06171 P003.1099;07332 R004.1460;09633 P003.1091;10079 P003.1077;12351 P003.1100;12458 R004.1459;12845 P003.1093;13160 P003.1081;09633 P003.1110;10079 P003.1107;12882 P003.1095;13241 P003.1085;12845 P003.1102;13160 P003.1088;14504 P003.1097;14565 P003.1089"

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-8561021) 67108864, degreeTerms% "06169 1;06174 -1;16544 -1;17314 -1;18664 -2;19586 -2;22943 -1;23316 -1;22142 -1;24315 -1;25901 -2;26814 -2;30475 -1;30965 -1;25143 -1;25203 -1;28288 -2;28380 -2;31366 -1;31721 -1;32122 -1;32581 -1;32699 -2;32843 -2;32952 -1;33079 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06174 R004.1383;16544 R004.1384;17314 R004.1385;18664 R004.1386;19586 R004.1387;18664 R004.1388;19586 R004.1389;22943 R004.1390;23316 R004.1391;22142 R004.1392;24315 R004.1393;25901 R004.1394;26814 R004.1395;25901 R004.1396;26814 R004.1397;30475 R004.1398;30965 R004.1399;25143 R004.1447;25203 R004.1401;28288 R004.1448;28380 R004.1403;28288 R004.1449;28380 R004.1405;31366 R004.1406;31721 R004.1407;32122 R004.1408;32581 R004.1409;32699 R004.1410;32843 R004.1411;32699 R004.1412;32843 R004.1413;32952 R004.1414;33079 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (879827) 16777216, degreeTerms% "06169 1;06173 -1;16752 -1;17314 -1;19423 -2;19586 -2;23233 -1;23316 -1;24202 -1;24315 -1;26572 -2;26814 -2;30922 -1;30965 -1;24571 -1;25203 -1;27567 -2;28380 -2;31681 -1;31721 -1;32546 -1;32581 -1;32765 -2;32843 -2;33010 -1;33079 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06173 R004.1383;16752 R004.1416;17314 R004.1385;19423 R004.1417;19586 R004.1387;19423 R004.1418;19586 R004.1389;23233 R004.1419;23316 R004.1391;24202 R004.1420;24315 R004.1393;26572 R004.1421;26814 R004.1395;26572 R004.1422;26814 R004.1397;30922 R004.1423;30965 R004.1399;24571 R004.1424;25203 R004.1401;27567 R004.1425;28380 R004.1403;27567 R004.1426;28380 R004.1405;31681 R004.1427;31721 R004.1407;32546 R004.1428;32581 R004.1409;32765 R004.1429;32843 R004.1411;32765 R004.1430;32843 R004.1413;33010 R004.1431;33079 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-491907) 67108864, degreeTerms% "06169 1;06172 -1;18393 -1;18664 -1;19423 -1;19586 -1;22697 -1;22943 -1;23233 -1;23316 -1;25766 -1;25901 -1;26572 -1;26814 -1;30439 -1;30475 -1;30922 -1;30965 -1;27422 -1;28288 -1;27567 -1;28380 -1;31332 -1;31366 -1;31681 -1;31721 -1;32633 -1;32699 -1;32765 -1;32843 -1;32894 -1;32952 -1;33010 -1;33079 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06172 R004.1432;18393 R004.1455;18664 R004.1386;19423 R004.1417;19586 R004.1387;22697 R004.1434;22943 R004.1390;23233 R004.1419;23316 R004.1391;25766 R004.1435;25901 R004.1394;26572 R004.1421;26814 R004.1395;30439 R004.1436;30475 R004.1398;30922 R004.1423;30965 R004.1399;27422 R004.1456;28288 R004.1448;27567 R004.1425;28380 R004.1403;31332 R004.1438;31366 R004.1406;31681 R004.1427;31721 R004.1407;32633 R004.1439;32699 R004.1410;32765 R004.1429;32843 R004.1411;32894 R004.1440;32952 R004.1414;33010 R004.1431;33079 R004.1415"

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-491907) 67108864, degreeTerms% "06169 1;06172 -1;18393 -1;18664 -1;19423 -1;19586 -1;22697 -1;22943 -1;23233 -1;23316 -1;25766 -1;25901 -1;26572 -1;26814 -1;30439 -1;30475 -1;30922 -1;30965 -1;27422 -1;28288 -1;27567 -1;28380 -1;31332 -1;31366 -1;31681 -1;31721 -1;32633 -1;32699 -1;32765 -1;32843 -1;32894 -1;32952 -1;33010 -1;33079 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1703707) 33554432, degreeTerms% "06169 1;06171 -1;21782 -1;22142 -1;24202 -1;24315 -1;25766 -2;25901 -2;26572 -2;26814 -2;30439 -1;30475 -1;30922 -1;30965 -1;32079 -1;32122 -1;32546 -1;32581 -1;32633 -2;32699 -2;32765 -2;32843 -2;32894 -1;32952 -1;33010 -1;33079 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06171 R004.1383;21782 R004.1441;22142 R004.1392;24202 R004.1420;24315 R004.1393;25766 R004.1435;25901 R004.1394;26572 R004.1421;26814 R004.1395;25766 R004.1442;25901 R004.1396;26572 R004.1422;26814 R004.1397;30439 R004.1436;30475 R004.1398;30922 R004.1423;30965 R004.1399;32079 R004.1452;32122 R004.1408;32546 R004.1428;32581 R004.1409;32633 R004.1439;32699 R004.1410;32765 R004.1429;32843 R004.1411;32633 R004.1444;32699 R004.1412;32765 R004.1430;32843 R004.1413;32894 R004.1440;32952 R004.1414;33010 R004.1431;33079 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06169 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1226495) 67108864, degreeTerms% "06169 1;06170 -1;24165 -1;25143 -1;24571 -1;25203 -1;27422 -2;28288 -2;27567 -2;28380 -2;31332 -1;31366 -1;31681 -1;31721 -1;32079 -1;32122 -1;32546 -1;32581 -1;32633 -2;32699 -2;32765 -2;32843 -2;32894 -1;32952 -1;33010 -1;33079 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06170 R004.1383;24165 R004.1445;25143 R004.1447;24571 R004.1424;25203 R004.1401;27422 R004.1456;28288 R004.1448;27567 R004.1425;28380 R004.1403;27422 R004.1458;28288 R004.1449;27567 R004.1426;28380 R004.1405;31332 R004.1438;31366 R004.1406;31681 R004.1427;31721 R004.1407;32079 R004.1452;32122 R004.1408;32546 R004.1428;32581 R004.1409;32633 R004.1439;32699 R004.1410;32765 R004.1429;32843 R004.1411;32633 R004.1444;32699 R004.1412;32765 R004.1430;32843 R004.1413;32894 R004.1440;32952 R004.1414;33010 R004.1431;33079 R004.1415"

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

end EN.Certificate.ReplayDegreeRows.Rows06976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-668761) 33554432, degreeTerms% "02437 1;02438 -1;06181 -1;07341 -1;09628 -1;10074 -1;09676 -1;10148 -1;12892 -1;13251 -1;12344 -1;12452 -1;12838 -1;13153 -1;12889 -1;13248 -1;14498 -1;14559 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02438 P003.1073;06181 P003.1103;07341 P003.1082;12344 P003.1094;12452 R004.1461;09628 P003.1101;10074 P003.1084;12838 P003.1095;13153 P003.1085;09676 P003.1104;10148 P003.1086;12889 P003.1096;13248 P003.1087;12892 P003.1102;13251 P003.1088;14498 P003.1097;14559 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1757999) 67108864, degreeTerms% "02437 1;02446 -1;04860 -1;07341 -1;07304 -1;10074 -1;07339 -1;10148 -1;12451 -1;13251 -1;07303 -1;12452 -1;10059 -1;13153 -1;10071 -1;13248 -1;13152 -1;14559 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02446 P003.1073;04860 P003.1074;07303 R004.1462;07304 P003.1076;10059 P003.1077;07339 P003.1078;10071 P003.1079;12451 P003.1080;13152 P003.1081;07341 P003.1082;12452 R004.1461;10074 P003.1084;13153 P003.1085;10148 P003.1086;13248 P003.1087;13251 P003.1088;14559 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2745259) 67108864, degreeTerms% "02437 1;02441 -1;06090 -1;09628 -1;07304 -1;10074 -1;12342 -1;12892 -1;12451 -1;13251 -1;09620 -1;12838 -1;10059 -1;13153 -1;12837 -1;14498 -1;13152 -1;14559 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02441 P003.1073;06090 P003.1099;07304 P003.1076;09620 P003.1091;10059 P003.1077;12342 P003.1100;12451 P003.1080;12837 P003.1093;13152 P003.1081;09628 P003.1101;10074 P003.1084;12838 P003.1095;13153 P003.1085;12892 P003.1102;13251 P003.1088;14498 P003.1097;14559 P003.1089"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-66485) 4194304, degreeTerms% "02437 1;02439 -1;06178 -1;09676 -1;07339 -1;10148 -1;12342 -1;12892 -1;12451 -1;13251 -1;09625 -1;12889 -1;10071 -1;13248 -1;12837 -1;14498 -1;13152 -1;14559 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02439 P003.1073;06178 P003.1106;07339 P003.1078;09625 P003.1092;10071 P003.1079;12342 P003.1100;12451 P003.1080;12837 P003.1093;13152 P003.1081;09676 P003.1104;10148 P003.1086;12889 P003.1096;13248 P003.1087;12892 P003.1102;13251 P003.1088;14498 P003.1097;14559 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02437 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-240759) 33554432, degreeTerms% "02437 1;02442 -1;06089 -1;12344 -1;07303 -1;12452 -1;09620 -1;12838 -1;10059 -1;13153 -1;09625 -1;12889 -1;10071 -1;13248 -1;12837 -1;14498 -1;13152 -1;14559 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02442 P003.1105;06089 P003.1090;07303 R004.1462;09620 P003.1091;10059 P003.1077;09625 P003.1092;10071 P003.1079;12837 P003.1093;13152 P003.1081;12344 P003.1094;12452 R004.1461;12838 P003.1095;13153 P003.1085;12889 P003.1096;13248 P003.1087;14498 P003.1097;14559 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1093693) 33554432, degreeTerms% "06175 1;06181 -1;16545 -1;17315 -1;18665 -1;19587 -1;18669 -1;19596 -1;22944 -1;23317 -1;22136 -1;24314 -1;25900 -1;26813 -1;25906 -1;26825 -1;30476 -1;30966 -1;25144 -1;25204 -1;28289 -1;28381 -1;28297 -1;28398 -1;31367 -1;31722 -1;32123 -1;32582 -1;32700 -1;32844 -1;32703 -1;32847 -1;32953 -1;33080 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06181 R004.1383;16545 R004.1384;17315 R004.1385;18665 R004.1386;19587 R004.1387;18669 R004.1388;19596 R004.1389;22944 R004.1390;23317 R004.1391;22136 R004.1392;24314 R004.1393;25900 R004.1394;26813 R004.1395;25906 R004.1396;26825 R004.1397;30476 R004.1398;30966 R004.1399;25144 R004.1447;25204 R004.1401;28289 R004.1448;28381 R004.1403;28297 R004.1449;28398 R004.1405;31367 R004.1406;31722 R004.1407;32123 R004.1408;32582 R004.1409;32700 R004.1410;32844 R004.1411;32703 R004.1412;32847 R004.1413;32953 R004.1414;33080 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (321261) 16777216, degreeTerms% "06175 1;06180 -1;16753 -1;17315 -1;19424 -1;19587 -1;19428 -1;19596 -1;23234 -1;23317 -1;24197 -1;24314 -1;26571 -1;26813 -1;26583 -1;26825 -1;30923 -1;30966 -1;24573 -1;25204 -1;27568 -1;28381 -1;27583 -1;28398 -1;31682 -1;31722 -1;32547 -1;32582 -1;32766 -1;32844 -1;32769 -1;32847 -1;33011 -1;33080 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06180 R004.1383;16753 R004.1416;17315 R004.1385;19424 R004.1417;19587 R004.1387;19428 R004.1418;19596 R004.1389;23234 R004.1419;23317 R004.1391;24197 R004.1420;24314 R004.1393;26571 R004.1421;26813 R004.1395;26583 R004.1422;26825 R004.1397;30923 R004.1423;30966 R004.1399;24573 R004.1424;25204 R004.1401;27568 R004.1425;28381 R004.1403;27583 R004.1426;28398 R004.1405;31682 R004.1427;31722 R004.1407;32547 R004.1428;32582 R004.1409;32766 R004.1429;32844 R004.1411;32769 R004.1430;32847 R004.1413;33011 R004.1431;33080 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-482065) 67108864, degreeTerms% "06175 1;06179 -1;18392 -1;18665 -1;19424 -1;19587 -1;22698 -1;22944 -1;23234 -1;23317 -1;25765 -1;25900 -1;26571 -1;26813 -1;30440 -1;30476 -1;30923 -1;30966 -1;27421 -1;28289 -1;27568 -1;28381 -1;31333 -1;31367 -1;31682 -1;31722 -1;32634 -1;32700 -1;32766 -1;32844 -1;32895 -1;32953 -1;33011 -1;33080 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06179 R004.1383;18392 R004.1455;18665 R004.1386;19424 R004.1417;19587 R004.1387;22698 R004.1434;22944 R004.1390;23234 R004.1419;23317 R004.1391;25765 R004.1435;25900 R004.1394;26571 R004.1421;26813 R004.1395;30440 R004.1436;30476 R004.1398;30923 R004.1423;30966 R004.1399;27421 R004.1456;28289 R004.1448;27568 R004.1425;28381 R004.1403;31333 R004.1438;31367 R004.1406;31682 R004.1427;31722 R004.1407;32634 R004.1439;32700 R004.1410;32766 R004.1429;32844 R004.1411;32895 R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (92087) 33554432, degreeTerms% "06175 1;06178 -1;18405 -1;18669 -1;19428 -1;19596 -1;22698 -1;22944 -1;23234 -1;23317 -1;25778 -1;25906 -1;26583 -1;26825 -1;30440 -1;30476 -1;30923 -1;30966 -1;27429 -1;28297 -1;27583 -1;28398 -1;31333 -1;31367 -1;31682 -1;31722 -1;32637 -1;32703 -1;32769 -1;32847 -1;32895 -1;32953 -1;33011 -1;33080 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06178 R004.1383;18405 R004.1450;18669 R004.1388;19428 R004.1418;19596 R004.1389;22698 R004.1434;22944 R004.1390;23234 R004.1419;23317 R004.1391;25778 R004.1442;25906 R004.1396;26583 R004.1422;26825 R004.1397;30440 R004.1436;30476 R004.1398;30923 R004.1423;30966 R004.1399;27429 R004.1446;28297 R004.1449;27583 R004.1426;28398 R004.1405;31333 R004.1438;31367 R004.1406;31682 R004.1427;31722 R004.1407;32637 R004.1444;32703 R004.1412;32769 R004.1430;32847 R004.1413;32895 R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-833057) 33554432, degreeTerms% "06175 1;06177 -1;21775 -1;22136 -1;24197 -1;24314 -1;25765 -1;25900 -1;26571 -1;26813 -1;25778 -1;25906 -1;26583 -1;26825 -1;30440 -1;30476 -1;30923 -1;30966 -1;32062 -1;32123 -1;32547 -1;32582 -1;32634 -1;32700 -1;32766 -1;32844 -1;32637 -1;32703 -1;32769 -1;32847 -1;32895 -1;32953 -1;33011 -1;33080 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06177 R004.1383;21775 R004.1457;22136 R004.1392;24197 R004.1420;24314 R004.1393;25765 R004.1435;25900 R004.1394;26571 R004.1421;26813 R004.1395;25778 R004.1442;25906 R004.1396;26583 R004.1422;26825 R004.1397;30440 R004.1436;30476 R004.1398;30923 R004.1423;30966 R004.1399;32062 R004.1452;32123 R004.1408;32547 R004.1428;32582 R004.1409;32634 R004.1439;32700 R004.1410;32766 R004.1429;32844 R004.1411;32637 R004.1444;32703 R004.1412;32769 R004.1430;32847 R004.1413;32895 R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06175 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1535193) 67108864, degreeTerms% "06175 1;06176 -1;24166 -1;25144 -1;24573 -1;25204 -1;27421 -1;28289 -1;27568 -1;28381 -1;27429 -1;28297 -1;27583 -1;28398 -1;31333 -1;31367 -1;31682 -1;31722 -1;32062 -1;32123 -1;32547 -1;32582 -1;32634 -1;32700 -1;32766 -1;32844 -1;32637 -1;32703 -1;32769 -1;32847 -1;32895 -1;32953 -1;33011 -1;33080 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06176 R004.1383;24166 R004.1445;25144 R004.1447;24573 R004.1424;25204 R004.1401;27421 R004.1456;28289 R004.1448;27568 R004.1425;28381 R004.1403;27429 R004.1446;28297 R004.1449;27583 R004.1426;28398 R004.1405;31333 R004.1438;31367 R004.1406;31682 R004.1427;31722 R004.1407;32062 R004.1452;32123 R004.1408;32547 R004.1428;32582 R004.1409;32634 R004.1439;32700 R004.1410;32766 R004.1429;32844 R004.1411;32637 R004.1444;32703 R004.1412;32769 R004.1430;32847 R004.1413;32895 R004.1440;32953 R004.1414;33011 R004.1431;33080 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-80573) 4194304, degreeTerms% "02464 1;02466 -1;06188 -1;07354 -1;09649 -1;10095 -1;09704 -1;10176 -1;12927 -1;13286 -1;12356 -1;12462 -1;12857 -1;13172 -1;12943 -1;13302 -1;14522 -1;14583 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02466 P003.1073;06188 P003.1106;07354 P003.1078;09649 P003.1092;10095 P003.1079;12356 P003.1100;12462 R004.1459;12857 P003.1093;13172 P003.1081;09704 P003.1104;10176 P003.1086;12927 P003.1096;13286 P003.1087;12943 P003.1102;13302 P003.1088;14522 P003.1097;14583 P003.1089"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-796893) 33554432, degreeTerms% "02464 1;02474 -1;04877 -1;07354 -1;07317 -1;10095 -1;07370 -1;10176 -1;12487 -1;13286 -1;07351 -1;12462 -1;10093 -1;13172 -1;10172 -1;13302 -1;13282 -1;14583 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02474 P003.1073;04877 P003.1074;07317 P003.1075;07351 R004.1460;10093 P003.1077;07354 P003.1078;10095 P003.1079;12462 R004.1459;13172 P003.1081;07370 P003.1082;12487 P003.1083;10172 P003.1084;13282 P003.1085;10176 P003.1086;13286 P003.1087;13302 P003.1088;14583 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-492909) 33554432, degreeTerms% "02464 1;02470 -1;06078 -1;09649 -1;07317 -1;10095 -1;12390 -1;12927 -1;12487 -1;13286 -1;09647 -1;12857 -1;10093 -1;13172 -1;12923 -1;14522 -1;13282 -1;14583 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02470 P003.1073;06078 P003.1090;07317 P003.1075;09647 P003.1091;10093 P003.1077;09649 P003.1092;10095 P003.1079;12857 P003.1093;13172 P003.1081;12390 P003.1094;12487 P003.1083;12923 P003.1095;13282 P003.1085;12927 P003.1096;13286 P003.1087;14522 P003.1097;14583 P003.1089"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-942469) 67108864, degreeTerms% "02464 1;02465 -1;06128 -1;09704 -1;07370 -1;10176 -1;12390 -1;12927 -1;12487 -1;13286 -1;09700 -1;12943 -1;10172 -1;13302 -1;12923 -1;14522 -1;13282 -1;14583 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02465 P003.1073;06128 P003.1103;07370 P003.1082;12390 P003.1094;12487 P003.1083;09700 P003.1101;10172 P003.1084;12923 P003.1095;13282 P003.1085;09704 P003.1104;10176 P003.1086;12927 P003.1096;13286 P003.1087;12943 P003.1102;13302 P003.1088;14522 P003.1097;14583 P003.1089"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02464 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (173513) 67108864, degreeTerms% "02464 1;02467 -1;06184 -1;12356 -1;07351 -1;12462 -1;09647 -1;12857 -1;10093 -1;13172 -1;09700 -1;12943 -1;10172 -1;13302 -1;12923 -1;14522 -1;13282 -1;14583 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02467 P003.1073;06184 P003.1099;07351 R004.1460;09647 P003.1091;10093 P003.1077;12356 P003.1100;12462 R004.1459;12857 P003.1093;13172 P003.1081;09700 P003.1101;10172 P003.1084;12923 P003.1095;13282 P003.1085;12943 P003.1102;13302 P003.1088;14522 P003.1097;14583 P003.1089"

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

end EN.Certificate.ReplayDegreeRows.Rows06992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-402815) 33554432, degreeTerms% "06182 1;06188 -1;16546 -1;17316 -1;18666 -1;19589 -1;18670 -1;19598 -1;22945 -1;23320 -1;22143 -1;24316 -1;25903 -1;26816 -1;25912 -1;26831 -1;30480 -1;30970 -1;25147 -1;25208 -1;28294 -1;28386 -1;28301 -1;28403 -1;31371 -1;31726 -1;32124 -1;32583 -1;32701 -1;32845 -1;32704 -1;32848 -1;32954 -1;33081 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06188 R004.1383;16546 R004.1384;17316 R004.1385;18666 R004.1386;19589 R004.1387;18670 R004.1388;19598 R004.1389;22945 R004.1390;23320 R004.1391;22143 R004.1392;24316 R004.1393;25903 R004.1394;26816 R004.1395;25912 R004.1396;26831 R004.1397;30480 R004.1398;30970 R004.1399;25147 R004.1447;25208 R004.1401;28294 R004.1448;28386 R004.1403;28301 R004.1449;28403 R004.1405;31371 R004.1406;31726 R004.1407;32124 R004.1408;32583 R004.1409;32701 R004.1410;32845 R004.1411;32704 R004.1412;32848 R004.1413;32954 R004.1414;33081 R004.1415"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-193539) 33554432, degreeTerms% "06182 1;06187 -1;16757 -1;17316 -1;19425 -1;19589 -1;19429 -1;19598 -1;23235 -1;23320 -1;24205 -1;24316 -1;26574 -1;26816 -1;26589 -1;26831 -1;30927 -1;30970 -1;24577 -1;25208 -1;27572 -1;28386 -1;27587 -1;28403 -1;31686 -1;31726 -1;32548 -1;32583 -1;32767 -1;32845 -1;32770 -1;32848 -1;33012 -1;33081 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06187 R004.1383;16757 R004.1416;17316 R004.1385;19425 R004.1417;19589 R004.1387;19429 R004.1418;19598 R004.1389;23235 R004.1419;23320 R004.1391;24205 R004.1420;24316 R004.1393;26574 R004.1421;26816 R004.1395;26589 R004.1422;26831 R004.1397;30927 R004.1423;30970 R004.1399;24577 R004.1424;25208 R004.1401;27572 R004.1425;28386 R004.1403;27587 R004.1426;28403 R004.1405;31686 R004.1427;31726 R004.1407;32548 R004.1428;32583 R004.1409;32767 R004.1429;32845 R004.1411;32770 R004.1430;32848 R004.1413;33012 R004.1431;33081 R004.1415"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-545963) 67108864, degreeTerms% "06182 1;06186 -1;18387 -1;18666 -1;19425 -1;19589 -1;22699 -1;22945 -1;23235 -1;23320 -1;25764 -1;25903 -1;26574 -1;26816 -1;30444 -1;30480 -1;30927 -1;30970 -1;27424 -1;28294 -1;27572 -1;28386 -1;31337 -1;31371 -1;31686 -1;31726 -1;32635 -1;32701 -1;32767 -1;32845 -1;32896 -1;32954 -1;33012 -1;33081 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06186 R004.1383;18387 R004.1455;18666 R004.1386;19425 R004.1417;19589 R004.1387;22699 R004.1434;22945 R004.1390;23235 R004.1419;23320 R004.1391;25764 R004.1435;25903 R004.1394;26574 R004.1421;26816 R004.1395;30444 R004.1436;30480 R004.1398;30927 R004.1423;30970 R004.1399;27424 R004.1456;28294 R004.1448;27572 R004.1425;28386 R004.1403;31337 R004.1438;31371 R004.1406;31686 R004.1427;31726 R004.1407;32635 R004.1439;32701 R004.1410;32767 R004.1429;32845 R004.1411;32896 R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5637) 524288, degreeTerms% "06182 1;06185 -1;18399 -1;18670 -1;19429 -1;19598 -1;22699 -1;22945 -1;23235 -1;23320 -1;25775 -1;25912 -1;26589 -1;26831 -1;30444 -1;30480 -1;30927 -1;30970 -1;27433 -1;28301 -1;27587 -1;28403 -1;31337 -1;31371 -1;31686 -1;31726 -1;32638 -1;32704 -1;32770 -1;32848 -1;32896 -1;32954 -1;33012 -1;33081 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06185 R004.1383;18399 R004.1463;18670 R004.1388;19429 R004.1418;19598 R004.1389;22699 R004.1434;22945 R004.1390;23235 R004.1419;23320 R004.1391;25775 R004.1442;25912 R004.1396;26589 R004.1422;26831 R004.1397;30444 R004.1436;30480 R004.1398;30927 R004.1423;30970 R004.1399;27433 R004.1446;28301 R004.1449;27587 R004.1426;28403 R004.1405;31337 R004.1438;31371 R004.1406;31686 R004.1427;31726 R004.1407;32638 R004.1444;32704 R004.1412;32770 R004.1430;32848 R004.1413;32896 R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-522141) 16777216, degreeTerms% "06182 1;06184 -1;21783 -1;22143 -1;24205 -1;24316 -1;25764 -1;25903 -1;26574 -1;26816 -1;25775 -1;25912 -1;26589 -1;26831 -1;30444 -1;30480 -1;30927 -1;30970 -1;32080 -1;32124 -1;32548 -1;32583 -1;32635 -1;32701 -1;32767 -1;32845 -1;32638 -1;32704 -1;32770 -1;32848 -1;32896 -1;32954 -1;33012 -1;33081 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06184 R004.1383;21783 R004.1441;22143 R004.1392;24205 R004.1420;24316 R004.1393;25764 R004.1435;25903 R004.1394;26574 R004.1421;26816 R004.1395;25775 R004.1442;25912 R004.1396;26589 R004.1422;26831 R004.1397;30444 R004.1436;30480 R004.1398;30927 R004.1423;30970 R004.1399;32080 R004.1452;32124 R004.1408;32548 R004.1428;32583 R004.1409;32635 R004.1439;32701 R004.1410;32767 R004.1429;32845 R004.1411;32638 R004.1444;32704 R004.1412;32770 R004.1430;32848 R004.1413;32896 R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06182 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-578837) 67108864, degreeTerms% "06182 1;06183 -1;24168 -1;25147 -1;24577 -1;25208 -1;27424 -1;28294 -1;27572 -1;28386 -1;27433 -1;28301 -1;27587 -1;28403 -1;31337 -1;31371 -1;31686 -1;31726 -1;32080 -1;32124 -1;32548 -1;32583 -1;32635 -1;32701 -1;32767 -1;32845 -1;32638 -1;32704 -1;32770 -1;32848 -1;32896 -1;32954 -1;33012 -1;33081 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06183 R004.1383;24168 R004.1445;25147 R004.1447;24577 R004.1424;25208 R004.1401;27424 R004.1456;28294 R004.1448;27572 R004.1425;28386 R004.1403;27433 R004.1446;28301 R004.1449;27587 R004.1426;28403 R004.1405;31337 R004.1438;31371 R004.1406;31686 R004.1427;31726 R004.1407;32080 R004.1452;32124 R004.1408;32548 R004.1428;32583 R004.1409;32635 R004.1439;32701 R004.1410;32767 R004.1429;32845 R004.1411;32638 R004.1444;32704 R004.1412;32770 R004.1430;32848 R004.1413;32896 R004.1440;32954 R004.1414;33012 R004.1431;33081 R004.1415"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1540361) 67108864, degreeTerms% "02421 1;02422 -1;06194 -1;07360 -1;09670 -2;10142 -2;12933 -1;13292 -1;12375 -1;12473 -1;12876 -2;13235 -2;14492 -1;14553 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02422 P003.1073;06194 P003.1103;07360 P003.1082;12375 P003.1094;12473 R004.1461;09670 P003.1101;10142 P003.1084;12876 P003.1095;13235 P003.1085;09670 P003.1104;10142 P003.1086;12876 P003.1096;13235 P003.1087;12933 P003.1102;13292 P003.1088;14492 P003.1097;14553 P003.1089"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-47477) 33554432, degreeTerms% "02421 1;02432 -1;04854 -1;07360 -1;07327 -2;10142 -2;12446 -1;13292 -1;07298 -1;12473 -1;10052 -2;13235 -2;13140 -1;14553 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02432 P003.1073;04854 P003.1074;07298 R004.1462;07327 P003.1076;10052 P003.1077;07327 P003.1078;10052 P003.1079;12446 P003.1080;13140 P003.1081;07360 P003.1082;12473 R004.1461;10142 P003.1084;13235 P003.1085;10142 P003.1086;13235 P003.1087;13292 P003.1088;14553 P003.1089"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3181) 8388608, degreeTerms% "02421 1;02424 -1;06165 -1;09670 -1;07327 -1;10142 -1;12336 -1;12933 -1;12446 -1;13292 -1;09613 -1;12876 -1;10052 -1;13235 -1;12831 -1;14492 -1;13140 -1;14553 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02424 P003.1098;06165 P003.1099;07327 P003.1076;09613 P003.1091;10052 P003.1077;12336 P003.1100;12446 P003.1080;12831 P003.1093;13140 P003.1081;09670 P003.1101;10142 P003.1084;12876 P003.1095;13235 P003.1085;12933 P003.1102;13292 P003.1088;14492 P003.1097;14553 P003.1089"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3181) 8388608, degreeTerms% "02421 1;02424 -1;06165 -1;09670 -1;07327 -1;10142 -1;12336 -1;12933 -1;12446 -1;13292 -1;09613 -1;12876 -1;10052 -1;13235 -1;12831 -1;14492 -1;13140 -1;14553 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02421 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-51355) 33554432, degreeTerms% "02421 1;02428 -1;06071 -1;12375 -1;07298 -1;12473 -1;09613 -2;12876 -2;10052 -2;13235 -2;12831 -1;14492 -1;13140 -1;14553 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02428 P003.1073;06071 P003.1090;07298 R004.1462;09613 P003.1091;10052 P003.1077;09613 P003.1092;10052 P003.1079;12831 P003.1093;13140 P003.1081;12375 P003.1094;12473 R004.1461;12876 P003.1095;13235 P003.1085;12876 P003.1096;13235 P003.1087;14492 P003.1097;14553 P003.1089"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2057321) 67108864, degreeTerms% "06189 1;06194 -1;16547 -1;17317 -1;18672 -2;19599 -2;22948 -1;23321 -1;22134 -1;24318 -1;25905 -2;26824 -2;30481 -1;30971 -1;25149 -1;25217 -1;28303 -2;28405 -2;31372 -1;31727 -1;32125 -1;32584 -1;32705 -2;32849 -2;32955 -1;33082 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06194 R004.1383;16547 R004.1384;17317 R004.1385;18672 R004.1386;19599 R004.1387;18672 R004.1388;19599 R004.1389;22948 R004.1390;23321 R004.1391;22134 R004.1392;24318 R004.1393;25905 R004.1394;26824 R004.1395;25905 R004.1396;26824 R004.1397;30481 R004.1398;30971 R004.1399;25149 R004.1447;25217 R004.1401;28303 R004.1448;28405 R004.1403;28303 R004.1449;28405 R004.1405;31372 R004.1406;31727 R004.1407;32125 R004.1408;32584 R004.1409;32705 R004.1410;32849 R004.1411;32705 R004.1412;32849 R004.1413;32955 R004.1414;33082 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-132847) 67108864, degreeTerms% "06189 1;06193 -1;16758 -1;17317 -1;19431 -2;19599 -2;23237 -1;23321 -1;24196 -1;24318 -1;26582 -2;26824 -2;30928 -1;30971 -1;24584 -1;25217 -1;27589 -2;28405 -2;31687 -1;31727 -1;32549 -1;32584 -1;32771 -2;32849 -2;33013 -1;33082 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06193 R004.1383;16758 R004.1416;17317 R004.1385;19431 R004.1417;19599 R004.1387;19431 R004.1418;19599 R004.1389;23237 R004.1419;23321 R004.1391;24196 R004.1420;24318 R004.1393;26582 R004.1421;26824 R004.1395;26582 R004.1422;26824 R004.1397;30928 R004.1423;30971 R004.1399;24584 R004.1424;25217 R004.1401;27589 R004.1425;28405 R004.1403;27589 R004.1426;28405 R004.1405;31687 R004.1427;31727 R004.1407;32549 R004.1428;32584 R004.1409;32771 R004.1429;32849 R004.1411;32771 R004.1430;32849 R004.1413;33013 R004.1431;33082 R004.1415"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-161829) 67108864, degreeTerms% "06189 1;06192 -1;18404 -1;18672 -1;19431 -1;19599 -1;22702 -1;22948 -1;23237 -1;23321 -1;25777 -1;25905 -1;26582 -1;26824 -1;30445 -1;30481 -1;30928 -1;30971 -1;27428 -1;28303 -1;27589 -1;28405 -1;31338 -1;31372 -1;31687 -1;31727 -1;32639 -1;32705 -1;32771 -1;32849 -1;32897 -1;32955 -1;33013 -1;33082 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06192 R004.1432;18404 R004.1455;18672 R004.1386;19431 R004.1417;19599 R004.1387;22702 R004.1434;22948 R004.1390;23237 R004.1419;23321 R004.1391;25777 R004.1435;25905 R004.1394;26582 R004.1421;26824 R004.1395;30445 R004.1436;30481 R004.1398;30928 R004.1423;30971 R004.1399;27428 R004.1456;28303 R004.1448;27589 R004.1425;28405 R004.1403;31338 R004.1438;31372 R004.1406;31687 R004.1427;31727 R004.1407;32639 R004.1439;32705 R004.1410;32771 R004.1429;32849 R004.1411;32897 R004.1440;32955 R004.1414;33013 R004.1431;33082 R004.1415"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-161829) 67108864, degreeTerms% "06189 1;06192 -1;18404 -1;18672 -1;19431 -1;19599 -1;22702 -1;22948 -1;23237 -1;23321 -1;25777 -1;25905 -1;26582 -1;26824 -1;30445 -1;30481 -1;30928 -1;30971 -1;27428 -1;28303 -1;27589 -1;28405 -1;31338 -1;31372 -1;31687 -1;31727 -1;32639 -1;32705 -1;32771 -1;32849 -1;32897 -1;32955 -1;33013 -1;33082 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-56905) 33554432, degreeTerms% "06189 1;06191 -1;21771 -1;22134 -1;24196 -1;24318 -1;25777 -2;25905 -2;26582 -2;26824 -2;30445 -1;30481 -1;30928 -1;30971 -1;32057 -1;32125 -1;32549 -1;32584 -1;32639 -2;32705 -2;32771 -2;32849 -2;32897 -1;32955 -1;33013 -1;33082 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06191 R004.1383;21771 R004.1457;22134 R004.1392;24196 R004.1420;24318 R004.1393;25777 R004.1435;25905 R004.1394;26582 R004.1421;26824 R004.1395;25777 R004.1442;25905 R004.1396;26582 R004.1422;26824 R004.1397;30445 R004.1436;30481 R004.1398;30928 R004.1423;30971 R004.1399;32057 R004.1452;32125 R004.1408;32549 R004.1428;32584 R004.1409;32639 R004.1439;32705 R004.1410;32771 R004.1429;32849 R004.1411;32639 R004.1444;32705 R004.1412;32771 R004.1430;32849 R004.1413;32897 R004.1440;32955 R004.1414;33013 R004.1431;33082 R004.1415"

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

end EN.Certificate.ReplayDegreeRows.Rows07008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06189 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1628515) 67108864, degreeTerms% "06189 1;06190 -1;24169 -1;25149 -1;24584 -1;25217 -1;27428 -2;28303 -2;27589 -2;28405 -2;31338 -1;31372 -1;31687 -1;31727 -1;32057 -1;32125 -1;32549 -1;32584 -1;32639 -2;32705 -2;32771 -2;32849 -2;32897 -1;32955 -1;33013 -1;33082 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06190 R004.1383;24169 R004.1445;25149 R004.1447;24584 R004.1424;25217 R004.1401;27428 R004.1456;28303 R004.1448;27589 R004.1425;28405 R004.1403;27428 R004.1458;28303 R004.1449;27589 R004.1426;28405 R004.1405;31338 R004.1438;31372 R004.1406;31687 R004.1427;31727 R004.1407;32057 R004.1452;32125 R004.1408;32549 R004.1428;32584 R004.1409;32639 R004.1439;32705 R004.1410;32771 R004.1429;32849 R004.1411;32639 R004.1444;32705 R004.1412;32771 R004.1430;32849 R004.1413;32897 R004.1440;32955 R004.1414;33013 R004.1431;33082 R004.1415"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-340621) 16777216, degreeTerms% "02478 1;02479 -1;06200 -1;07383 -1;09689 -2;10161 -2;12958 -1;13317 -1;12386 -1;12483 -1;12903 -2;13262 -2;14527 -1;14588 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02479 P003.1073;06200 P003.1103;07383 P003.1082;12386 P003.1094;12483 R004.1461;09689 P003.1101;10161 P003.1084;12903 P003.1095;13262 P003.1085;09689 P003.1104;10161 P003.1086;12903 P003.1096;13262 P003.1087;12958 P003.1102;13317 P003.1088;14527 P003.1097;14588 P003.1089"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (85009) 16777216, degreeTerms% "02478 1;02489 -1;04882 -1;07383 -1;07346 -2;10161 -2;12466 -1;13317 -1;07321 -1;12483 -1;10106 -2;13262 -2;13184 -1;14588 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02489 P003.1073;04882 P003.1074;07321 R004.1462;07346 P003.1076;10106 P003.1077;07346 P003.1078;10106 P003.1079;12466 P003.1080;13184 P003.1081;07383 P003.1082;12483 R004.1461;10161 P003.1084;13262 P003.1085;10161 P003.1086;13262 P003.1087;13317 P003.1088;14588 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-495973) 67108864, degreeTerms% "02478 1;02481 -1;06121 -1;09689 -1;07346 -1;10161 -1;12360 -1;12958 -1;12466 -1;13317 -1;09660 -1;12903 -1;10106 -1;13262 -1;12869 -1;14527 -1;13184 -1;14588 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02481 P003.1098;06121 P003.1099;07346 P003.1076;09660 P003.1091;10106 P003.1077;12360 P003.1100;12466 P003.1080;12869 P003.1093;13184 P003.1081;09689 P003.1101;10161 P003.1084;12903 P003.1095;13262 P003.1085;12958 P003.1102;13317 P003.1088;14527 P003.1097;14588 P003.1089"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-495973) 67108864, degreeTerms% "02478 1;02481 -1;06121 -1;09689 -1;07346 -1;10161 -1;12360 -1;12958 -1;12466 -1;13317 -1;09660 -1;12903 -1;10106 -1;13262 -1;12869 -1;14527 -1;13184 -1;14588 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02478 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-220655) 33554432, degreeTerms% "02478 1;02485 -1;06102 -1;12386 -1;07321 -1;12483 -1;09660 -2;12903 -2;10106 -2;13262 -2;12869 -1;14527 -1;13184 -1;14588 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02485 P003.1073;06102 P003.1090;07321 R004.1462;09660 P003.1091;10106 P003.1077;09660 P003.1092;10106 P003.1079;12869 P003.1093;13184 P003.1081;12386 P003.1094;12483 R004.1461;12903 P003.1095;13262 P003.1085;12903 P003.1096;13262 P003.1087;14527 P003.1097;14588 P003.1089"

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
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-12651) 1048576, degreeTerms% "06195 1;06200 -1;16548 -1;17319 -1;18673 -2;19601 -2;22949 -1;23323 -1;22137 -1;24320 -1;25908 -2;26827 -2;30483 -1;30973 -1;25151 -1;25221 -1;28306 -2;28410 -2;31374 -1;31729 -1;32126 -1;32585 -1;32706 -2;32850 -2;32956 -1;33083 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06200 R004.1383;16548 R004.1384;17319 R004.1385;18673 R004.1386;19601 R004.1387;18673 R004.1388;19601 R004.1389;22949 R004.1390;23323 R004.1391;22137 R004.1392;24320 R004.1393;25908 R004.1394;26827 R004.1395;25908 R004.1396;26827 R004.1397;30483 R004.1398;30973 R004.1399;25151 R004.1447;25221 R004.1401;28306 R004.1448;28410 R004.1403;28306 R004.1449;28410 R004.1405;31374 R004.1406;31729 R004.1407;32126 R004.1408;32585 R004.1409;32706 R004.1410;32850 R004.1411;32706 R004.1412;32850 R004.1413;32956 R004.1414;33083 R004.1415"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-197365) 67108864, degreeTerms% "06195 1;06199 -1;16762 -1;17319 -1;19432 -2;19601 -2;23238 -1;23323 -1;24200 -1;24320 -1;26585 -2;26827 -2;30931 -1;30973 -1;24588 -1;25221 -1;27593 -2;28410 -2;31690 -1;31729 -1;32550 -1;32585 -1;32772 -2;32850 -2;33014 -1;33083 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06199 R004.1383;16762 R004.1416;17319 R004.1385;19432 R004.1417;19601 R004.1387;19432 R004.1418;19601 R004.1389;23238 R004.1419;23323 R004.1391;24200 R004.1420;24320 R004.1393;26585 R004.1421;26827 R004.1395;26585 R004.1422;26827 R004.1397;30931 R004.1423;30973 R004.1399;24588 R004.1424;25221 R004.1401;27593 R004.1425;28410 R004.1403;27593 R004.1426;28410 R004.1405;31690 R004.1427;31729 R004.1407;32550 R004.1428;32585 R004.1409;32772 R004.1429;32850 R004.1411;32772 R004.1430;32850 R004.1413;33014 R004.1431;33083 R004.1415"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-485355) 67108864, degreeTerms% "06195 1;06198 -1;18398 -1;18673 -1;19432 -1;19601 -1;22703 -1;22949 -1;23238 -1;23323 -1;25774 -1;25908 -1;26585 -1;26827 -1;30448 -1;30483 -1;30931 -1;30973 -1;27431 -1;28306 -1;27593 -1;28410 -1;31341 -1;31374 -1;31690 -1;31729 -1;32640 -1;32706 -1;32772 -1;32850 -1;32898 -1;32956 -1;33014 -1;33083 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06198 R004.1432;18398 R004.1455;18673 R004.1386;19432 R004.1417;19601 R004.1387;22703 R004.1434;22949 R004.1390;23238 R004.1419;23323 R004.1391;25774 R004.1435;25908 R004.1394;26585 R004.1421;26827 R004.1395;30448 R004.1436;30483 R004.1398;30931 R004.1423;30973 R004.1399;27431 R004.1456;28306 R004.1448;27593 R004.1425;28410 R004.1403;31341 R004.1438;31374 R004.1406;31690 R004.1427;31729 R004.1407;32640 R004.1439;32706 R004.1410;32772 R004.1429;32850 R004.1411;32898 R004.1440;32956 R004.1414;33014 R004.1431;33083 R004.1415"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-485355) 67108864, degreeTerms% "06195 1;06198 -1;18398 -1;18673 -1;19432 -1;19601 -1;22703 -1;22949 -1;23238 -1;23323 -1;25774 -1;25908 -1;26585 -1;26827 -1;30448 -1;30483 -1;30931 -1;30973 -1;27431 -1;28306 -1;27593 -1;28410 -1;31341 -1;31374 -1;31690 -1;31729 -1;32640 -1;32706 -1;32772 -1;32850 -1;32898 -1;32956 -1;33014 -1;33083 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-559909) 67108864, degreeTerms% "06195 1;06197 -1;21776 -1;22137 -1;24200 -1;24320 -1;25774 -2;25908 -2;26585 -2;26827 -2;30448 -1;30483 -1;30931 -1;30973 -1;32064 -1;32126 -1;32550 -1;32585 -1;32640 -2;32706 -2;32772 -2;32850 -2;32898 -1;32956 -1;33014 -1;33083 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06197 R004.1383;21776 R004.1457;22137 R004.1392;24200 R004.1420;24320 R004.1393;25774 R004.1435;25908 R004.1394;26585 R004.1421;26827 R004.1395;25774 R004.1442;25908 R004.1396;26585 R004.1422;26827 R004.1397;30448 R004.1436;30483 R004.1398;30931 R004.1423;30973 R004.1399;32064 R004.1452;32126 R004.1408;32550 R004.1428;32585 R004.1409;32640 R004.1439;32706 R004.1410;32772 R004.1429;32850 R004.1411;32640 R004.1444;32706 R004.1412;32772 R004.1430;32850 R004.1413;32898 R004.1440;32956 R004.1414;33014 R004.1431;33083 R004.1415"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨761, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06195 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-759443) 67108864, degreeTerms% "06195 1;06196 -1;24171 -1;25151 -1;24588 -1;25221 -1;27431 -2;28306 -2;27593 -2;28410 -2;31341 -1;31374 -1;31690 -1;31729 -1;32064 -1;32126 -1;32550 -1;32585 -1;32640 -2;32706 -2;32772 -2;32850 -2;32898 -1;32956 -1;33014 -1;33083 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06196 R004.1383;24171 R004.1445;25151 R004.1447;24588 R004.1424;25221 R004.1401;27431 R004.1456;28306 R004.1448;27593 R004.1425;28410 R004.1403;27431 R004.1458;28306 R004.1449;27593 R004.1426;28410 R004.1405;31341 R004.1438;31374 R004.1406;31690 R004.1427;31729 R004.1407;32064 R004.1452;32126 R004.1408;32550 R004.1428;32585 R004.1409;32640 R004.1439;32706 R004.1410;32772 R004.1429;32850 R004.1411;32640 R004.1444;32706 R004.1412;32772 R004.1430;32850 R004.1413;32898 R004.1440;32956 R004.1414;33014 R004.1431;33083 R004.1415"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2310863) 67108864, degreeTerms% "02496 1;02498 -1;06206 -1;07405 -1;09736 -2;10208 -2;13028 -1;13387 -1;12410 -1;12499 -1;12987 -2;13346 -2;14534 -1;14595 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02498 P003.1073;06206 P003.1106;07405 P003.1078;09736 P003.1092;10208 P003.1079;12410 P003.1100;12499 R004.1459;12987 P003.1093;13346 P003.1081;09736 R004.1451;10208 P003.1108;13028 P003.1096;13387 P003.1087;12987 P003.1102;13346 P003.1088;14534 P003.1097;14595 P003.1089"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (796859) 67108864, degreeTerms% "02496 1;02503 -1;04898 -1;07405 -1;07388 -2;10208 -2;12507 -1;13387 -1;07403 -1;12499 -1;10206 -2;13346 -2;13384 -1;14595 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02503 P003.1073;04898 P003.1074;07388 P003.1075;07403 R004.1460;10206 P003.1077;07405 P003.1078;10208 P003.1079;12499 R004.1459;13346 P003.1081;07388 P003.1082;12507 P003.1083;10206 P003.1107;13384 P003.1085;10208 P003.1108;13387 P003.1087;13346 P003.1088;14595 P003.1089"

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
  DegreeReuse.fromVerified 3 ⟨207, (1, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02496 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-413857) 67108864, degreeTerms% "02496 1;02497 -1;06109 -1;09736 -1;07388 -1;10208 -1;12424 -1;13028 -1;12507 -1;13387 -1;09734 -1;12987 -1;10206 -1;13346 -1;13025 -1;14534 -1;13384 -1;14595 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02497 P003.1109;06109 P003.1090;07388 P003.1075;09734 P003.1091;10206 P003.1077;09736 P003.1092;10208 P003.1079;12987 P003.1093;13346 P003.1081;12424 P003.1094;12507 P003.1083;13025 P003.1095;13384 P003.1085;13028 P003.1096;13387 P003.1087;14534 P003.1097;14595 P003.1089"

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-413857) 67108864, degreeTerms% "02496 1;02497 -1;06109 -1;09736 -1;07388 -1;10208 -1;12424 -1;13028 -1;12507 -1;13387 -1;09734 -1;12987 -1;10206 -1;13346 -1;13025 -1;14534 -1;13384 -1;14595 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07024
end
