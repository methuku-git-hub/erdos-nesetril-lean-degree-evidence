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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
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
namespace EN.Certificate.ReplayDegreeRows.Rows07168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4856527) 67108864, degreeTerms% "06284 1;06285 -1;24693 -1;25174 -1;24913 -1;25387 -1;27499 -1;28342 -1;27843 -1;29031 -1;28453 -1;28563 -1;29105 -1;29237 -1;31389 -1;31435 -1;31746 -1;31800 -1;32129 -1;32180 -1;32604 -1;32670 -1;33101 -1;33143 -1;33210 -1;33288 -1;33321 -1;33359 -1;33423 -1;33501 -1;33567 -1;33645 -1;33723 -1;33814 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06285 R004.1464;24693 R004.1527;25174 R004.1481;24913 R004.1505;25387 R004.1482;27499 R004.1517;28342 R004.1483;27843 R004.1506;29031 R004.1484;28453 R004.1523;28563 R004.1485;29105 R004.1507;29237 R004.1486;31389 R004.1532;31435 R004.1487;31746 R004.1531;31800 R004.1488;32129 R004.1535;32180 R004.1489;32604 R004.1509;32670 R004.1490;33101 R004.1519;33143 R004.1491;33210 R004.1510;33288 R004.1492;33321 R004.1524;33359 R004.1493;33423 R004.1511;33501 R004.1494;33567 R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6417855) 67108864, degreeTerms% "02754 1;02756 -1;06297 -1;07859 -1;09683 -1;10702 -1;10332 -1;11241 -1;13584 -1;14023 -1;12543 -1;12995 -1;12950 -1;13797 -1;14668 -1;14878 -1;14813 -1;15116 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02756 P000.0000;06297 P000.0001;09683 P000.0002;07859 P000.0003;10702 P000.0004;12543 P000.0046;12950 P000.0006;12995 P000.0007;13797 P000.0008;10332 P000.0034;13584 P000.0010;11241 P000.0011;14023 P000.0012;14668 P000.0047;14813 P000.0014;14878 P000.0031;15116 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1209377) 33554432, degreeTerms% "02754 1;02763 -1;05676 -1;07859 -1;07703 -1;10702 -1;10006 -1;11241 -1;13083 -1;14023 -1;09728 -1;12995 -1;10616 -1;13797 -1;13539 -1;14878 -1;13915 -1;15116 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02763 P000.0000;05676 P000.0029;07703 P000.0026;09728 P000.0036;10616 P000.0028;07859 P000.0003;10702 P000.0004;12995 P000.0007;13797 P000.0008;10006 P000.0019;13083 P000.0020;13539 P000.0023;13915 P000.0024;11241 P000.0011;14023 P000.0012;14878 P000.0031;15116 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (947895) 67108864, degreeTerms% "02754 1;02768 -1;05612 -1;09683 -1;07703 -1;10702 -1;09850 -1;13584 -1;13083 -1;14023 -1;07770 -1;12950 -1;10616 -1;13797 -1;11103 -1;14813 -1;13915 -1;15116 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02768 P000.0000;05612 P000.0025;07703 P000.0026;07770 P000.0027;10616 P000.0028;09683 P000.0002;10702 P000.0004;12950 P000.0006;13797 P000.0008;09850 P000.0018;13083 P000.0020;11103 P000.0022;13915 P000.0024;13584 P000.0010;14023 P000.0012;14813 P000.0014;15116 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1811655) 67108864, degreeTerms% "02754 1;02755 -1;08269 -1;10332 -1;10006 -1;11241 -1;09850 -1;13584 -1;13083 -1;14023 -1;10321 -1;14668 -1;13539 -1;14878 -1;11103 -1;14813 -1;13915 -1;15116 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02755 P000.0000;08269 P000.0017;09850 P000.0018;10006 P000.0019;13083 P000.0020;10321 P000.0040;11103 P000.0022;13539 P000.0023;13915 P000.0024;10332 P000.0034;13584 P000.0010;11241 P000.0011;14023 P000.0012;14668 P000.0047;14813 P000.0014;14878 P000.0031;15116 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02754 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2411649) 67108864, degreeTerms% "02754 1;02759 -1;06279 -1;12543 -1;09728 -1;12995 -1;07770 -1;12950 -1;10616 -1;13797 -1;10321 -1;14668 -1;13539 -1;14878 -1;11103 -1;14813 -1;13915 -1;15116 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02759 P000.0000;06279 P000.0032;07770 P000.0027;09728 P000.0036;10616 P000.0028;12543 P000.0046;12950 P000.0006;12995 P000.0007;13797 P000.0008;10321 P000.0040;11103 P000.0022;13539 P000.0023;13915 P000.0024;14668 P000.0047;14813 P000.0014;14878 P000.0031;15116 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3368767) 67108864, degreeTerms% "06291 1;06297 -1;16562 -1;17335 -1;18646 -1;19631 -1;18719 -1;19741 -1;22979 -1;23345 -1;22189 -1;24340 -1;25880 -1;26867 -1;26288 -1;27081 -1;30548 -1;31049 -1;25176 -1;25389 -1;28345 -1;29034 -1;28566 -1;29240 -1;31436 -1;31801 -1;32181 -1;32671 -1;33144 -1;33289 -1;33360 -1;33502 -1;33646 -1;33815 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06297 R004.1464;16562 R004.1465;17335 R004.1466;18646 R004.1467;19631 R004.1468;18719 R004.1528;19741 R004.1470;22979 R004.1471;23345 R004.1472;22189 R004.1473;24340 R004.1474;25880 R004.1475;26867 R004.1476;26288 R004.1529;27081 R004.1478;30548 R004.1479;31049 R004.1480;25176 R004.1481;25389 R004.1482;28345 R004.1483;29034 R004.1484;28566 R004.1485;29240 R004.1486;31436 R004.1487;31801 R004.1488;32181 R004.1489;32671 R004.1490;33144 R004.1491;33289 R004.1492;33360 R004.1493;33502 R004.1494;33646 R004.1495;33815 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6226027) 67108864, degreeTerms% "06291 1;06296 -1;16965 -1;17335 -1;19447 -1;19631 -1;19520 -1;19741 -1;23254 -1;23345 -1;24220 -1;24340 -1;26614 -1;26867 -1;26991 -1;27081 -1;30989 -1;31049 -1;24926 -1;25389 -1;27860 -1;29034 -1;29108 -1;29240 -1;31747 -1;31801 -1;32605 -1;32671 -1;33211 -1;33289 -1;33424 -1;33502 -1;33724 -1;33815 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06296 R004.1464;16965 R004.1497;17335 R004.1466;19447 R004.1498;19631 R004.1468;19520 R004.1499;19741 R004.1470;23254 R004.1500;23345 R004.1472;24220 R004.1536;24340 R004.1474;26614 R004.1502;26867 R004.1476;26991 R004.1530;27081 R004.1478;30989 R004.1504;31049 R004.1480;24926 R004.1505;25389 R004.1482;27860 R004.1506;29034 R004.1484;29108 R004.1507;29240 R004.1486;31747 R004.1531;31801 R004.1488;32605 R004.1509;32671 R004.1490;33211 R004.1510;33289 R004.1492;33424 R004.1511;33502 R004.1494;33724 R004.1512;33815 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2212633) 67108864, degreeTerms% "06291 1;06295 -1;18036 -1;18646 -1;19447 -1;19631 -1;22723 -1;22979 -1;23254 -1;23345 -1;24775 -1;25880 -1;26614 -1;26867 -1;30497 -1;30548 -1;30989 -1;31049 -1;27494 -1;28345 -1;27860 -1;29034 -1;31390 -1;31436 -1;31747 -1;31801 -1;33102 -1;33144 -1;33211 -1;33289 -1;33568 -1;33646 -1;33724 -1;33815 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06295 R004.1464;18036 R004.1513;18646 R004.1467;19447 R004.1498;19631 R004.1468;22723 R004.1514;22979 R004.1471;23254 R004.1500;23345 R004.1472;24775 R004.1515;25880 R004.1475;26614 R004.1502;26867 R004.1476;30497 R004.1516;30548 R004.1479;30989 R004.1504;31049 R004.1480;27494 R004.1517;28345 R004.1483;27860 R004.1506;29034 R004.1484;31390 R004.1532;31436 R004.1487;31747 R004.1531;31801 R004.1488;33102 R004.1519;33144 R004.1491;33211 R004.1510;33289 R004.1492;33568 R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-402309) 67108864, degreeTerms% "06291 1;06294 -1;18442 -1;18719 -1;19520 -1;19741 -1;22723 -1;22979 -1;23254 -1;23345 -1;26066 -1;26288 -1;26991 -1;27081 -1;30497 -1;30548 -1;30989 -1;31049 -1;28456 -1;28566 -1;29108 -1;29240 -1;31390 -1;31436 -1;31747 -1;31801 -1;33322 -1;33360 -1;33424 -1;33502 -1;33568 -1;33646 -1;33724 -1;33815 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06294 R004.1464;18442 R004.1521;18719 R004.1528;19520 R004.1499;19741 R004.1470;22723 R004.1514;22979 R004.1471;23254 R004.1500;23345 R004.1472;26066 R004.1522;26288 R004.1529;26991 R004.1530;27081 R004.1478;30497 R004.1516;30548 R004.1479;30989 R004.1504;31049 R004.1480;28456 R004.1523;28566 R004.1485;29108 R004.1507;29240 R004.1486;31390 R004.1532;31436 R004.1487;31747 R004.1531;31801 R004.1488;33322 R004.1524;33360 R004.1493;33424 R004.1511;33502 R004.1494;33568 R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5906519) 67108864, degreeTerms% "06291 1;06293 -1;21805 -1;22189 -1;24220 -1;24340 -1;24775 -1;25880 -1;26614 -1;26867 -1;26066 -1;26288 -1;26991 -1;27081 -1;30497 -1;30548 -1;30989 -1;31049 -1;32141 -1;32181 -1;32605 -1;32671 -1;33102 -1;33144 -1;33211 -1;33289 -1;33322 -1;33360 -1;33424 -1;33502 -1;33568 -1;33646 -1;33724 -1;33815 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06293 R004.1464;21805 R004.1537;22189 R004.1473;24220 R004.1536;24340 R004.1474;24775 R004.1515;25880 R004.1475;26614 R004.1502;26867 R004.1476;26066 R004.1522;26288 R004.1529;26991 R004.1530;27081 R004.1478;30497 R004.1516;30548 R004.1479;30989 R004.1504;31049 R004.1480;32141 R004.1535;32181 R004.1489;32605 R004.1509;32671 R004.1490;33102 R004.1519;33144 R004.1491;33211 R004.1510;33289 R004.1492;33322 R004.1524;33360 R004.1493;33424 R004.1511;33502 R004.1494;33568 R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06291 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5783765) 33554432, degreeTerms% "06291 1;06292 -1;24707 -1;25176 -1;24926 -1;25389 -1;27494 -1;28345 -1;27860 -1;29034 -1;28456 -1;28566 -1;29108 -1;29240 -1;31390 -1;31436 -1;31747 -1;31801 -1;32141 -1;32181 -1;32605 -1;32671 -1;33102 -1;33144 -1;33211 -1;33289 -1;33322 -1;33360 -1;33424 -1;33502 -1;33568 -1;33646 -1;33724 -1;33815 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06292 R004.1464;24707 R004.1527;25176 R004.1481;24926 R004.1505;25389 R004.1482;27494 R004.1517;28345 R004.1483;27860 R004.1506;29034 R004.1484;28456 R004.1523;28566 R004.1485;29108 R004.1507;29240 R004.1486;31390 R004.1532;31436 R004.1487;31747 R004.1531;31801 R004.1488;32141 R004.1535;32181 R004.1489;32605 R004.1509;32671 R004.1490;33102 R004.1519;33144 R004.1491;33211 R004.1510;33289 R004.1492;33322 R004.1524;33360 R004.1493;33424 R004.1511;33502 R004.1494;33568 R004.1520;33646 R004.1495;33724 R004.1512;33815 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2015649) 33554432, degreeTerms% "06298 1;06304 -1;16563 -1;17336 -1;18657 -1;19632 -1;18723 -1;19742 -1;22982 -1;23346 -1;22205 -1;24342 -1;25892 -1;26869 -1;26298 -1;27082 -1;30549 -1;31050 -1;25155 -1;25380 -1;28331 -1;29023 -1;28552 -1;29224 -1;31437 -1;31802 -1;32182 -1;32672 -1;33145 -1;33290 -1;33361 -1;33503 -1;33647 -1;33816 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06304 R004.1464;16563 R004.1465;17336 R004.1466;18657 R004.1467;19632 R004.1468;18723 R004.1469;19742 R004.1470;22982 R004.1471;23346 R004.1472;22205 R004.1473;24342 R004.1474;25892 R004.1475;26869 R004.1476;26298 R004.1477;27082 R004.1478;30549 R004.1479;31050 R004.1480;25155 R004.1481;25380 R004.1482;28331 R004.1483;29023 R004.1484;28552 R004.1485;29224 R004.1486;31437 R004.1487;31802 R004.1488;32182 R004.1489;32672 R004.1490;33145 R004.1491;33290 R004.1492;33361 R004.1493;33503 R004.1494;33647 R004.1495;33816 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-332897) 33554432, degreeTerms% "06298 1;06303 -1;16966 -1;17336 -1;19448 -1;19632 -1;19522 -1;19742 -1;23256 -1;23346 -1;24221 -1;24342 -1;26616 -1;26869 -1;26993 -1;27082 -1;30990 -1;31050 -1;24921 -1;25380 -1;27853 -1;29023 -1;29092 -1;29224 -1;31738 -1;31802 -1;32606 -1;32672 -1;33212 -1;33290 -1;33425 -1;33503 -1;33725 -1;33816 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06303 R004.1464;16966 R004.1497;17336 R004.1466;19448 R004.1498;19632 R004.1468;19522 R004.1499;19742 R004.1470;23256 R004.1500;23346 R004.1472;24221 R004.1501;24342 R004.1474;26616 R004.1502;26869 R004.1476;26993 R004.1530;27082 R004.1478;30990 R004.1504;31050 R004.1480;24921 R004.1505;25380 R004.1482;27853 R004.1506;29023 R004.1484;29092 R004.1507;29224 R004.1486;31738 R004.1508;31802 R004.1488;32606 R004.1509;32672 R004.1490;33212 R004.1510;33290 R004.1492;33425 R004.1511;33503 R004.1494;33725 R004.1512;33816 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2747821) 67108864, degreeTerms% "06298 1;06302 -1;18049 -1;18657 -1;19448 -1;19632 -1;22726 -1;22982 -1;23256 -1;23346 -1;24798 -1;25892 -1;26616 -1;26869 -1;30498 -1;30549 -1;30990 -1;31050 -1;27504 -1;28331 -1;27853 -1;29023 -1;31382 -1;31437 -1;31738 -1;31802 -1;33103 -1;33145 -1;33212 -1;33290 -1;33569 -1;33647 -1;33725 -1;33816 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06302 R004.1464;18049 R004.1513;18657 R004.1467;19448 R004.1498;19632 R004.1468;22726 R004.1514;22982 R004.1471;23256 R004.1500;23346 R004.1472;24798 R004.1515;25892 R004.1475;26616 R004.1502;26869 R004.1476;30498 R004.1516;30549 R004.1479;30990 R004.1504;31050 R004.1480;27504 R004.1517;28331 R004.1483;27853 R004.1506;29023 R004.1484;31382 R004.1518;31437 R004.1487;31738 R004.1508;31802 R004.1488;33103 R004.1519;33145 R004.1491;33212 R004.1510;33290 R004.1492;33569 R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1820213) 33554432, degreeTerms% "06298 1;06301 -1;18446 -1;18723 -1;19522 -1;19742 -1;22726 -1;22982 -1;23256 -1;23346 -1;26078 -1;26298 -1;26993 -1;27082 -1;30498 -1;30549 -1;30990 -1;31050 -1;28442 -1;28552 -1;29092 -1;29224 -1;31382 -1;31437 -1;31738 -1;31802 -1;33323 -1;33361 -1;33425 -1;33503 -1;33569 -1;33647 -1;33725 -1;33816 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06301 R004.1464;18446 R004.1521;18723 R004.1469;19522 R004.1499;19742 R004.1470;22726 R004.1514;22982 R004.1471;23256 R004.1500;23346 R004.1472;26078 R004.1522;26298 R004.1477;26993 R004.1530;27082 R004.1478;30498 R004.1516;30549 R004.1479;30990 R004.1504;31050 R004.1480;28442 R004.1523;28552 R004.1485;29092 R004.1507;29224 R004.1486;31382 R004.1518;31437 R004.1487;31738 R004.1508;31802 R004.1488;33323 R004.1524;33361 R004.1493;33425 R004.1511;33503 R004.1494;33569 R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5777205) 67108864, degreeTerms% "06298 1;06300 -1;21813 -1;22205 -1;24221 -1;24342 -1;24798 -1;25892 -1;26616 -1;26869 -1;26078 -1;26298 -1;26993 -1;27082 -1;30498 -1;30549 -1;30990 -1;31050 -1;32142 -1;32182 -1;32606 -1;32672 -1;33103 -1;33145 -1;33212 -1;33290 -1;33323 -1;33361 -1;33425 -1;33503 -1;33569 -1;33647 -1;33725 -1;33816 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06300 R004.1464;21813 R004.1525;22205 R004.1473;24221 R004.1501;24342 R004.1474;24798 R004.1515;25892 R004.1475;26616 R004.1502;26869 R004.1476;26078 R004.1522;26298 R004.1477;26993 R004.1530;27082 R004.1478;30498 R004.1516;30549 R004.1479;30990 R004.1504;31050 R004.1480;32142 R004.1526;32182 R004.1489;32606 R004.1509;32672 R004.1490;33103 R004.1519;33145 R004.1491;33212 R004.1510;33290 R004.1492;33323 R004.1524;33361 R004.1493;33425 R004.1511;33503 R004.1494;33569 R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06298 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (305115) 67108864, degreeTerms% "06298 1;06299 -1;24696 -1;25155 -1;24921 -1;25380 -1;27504 -1;28331 -1;27853 -1;29023 -1;28442 -1;28552 -1;29092 -1;29224 -1;31382 -1;31437 -1;31738 -1;31802 -1;32142 -1;32182 -1;32606 -1;32672 -1;33103 -1;33145 -1;33212 -1;33290 -1;33323 -1;33361 -1;33425 -1;33503 -1;33569 -1;33647 -1;33725 -1;33816 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06299 R004.1464;24696 R004.1527;25155 R004.1481;24921 R004.1505;25380 R004.1482;27504 R004.1517;28331 R004.1483;27853 R004.1506;29023 R004.1484;28442 R004.1523;28552 R004.1485;29092 R004.1507;29224 R004.1486;31382 R004.1518;31437 R004.1487;31738 R004.1508;31802 R004.1488;32142 R004.1526;32182 R004.1489;32606 R004.1509;32672 R004.1490;33103 R004.1519;33145 R004.1491;33212 R004.1510;33290 R004.1492;33323 R004.1524;33361 R004.1493;33425 R004.1511;33503 R004.1494;33569 R004.1520;33647 R004.1495;33725 R004.1512;33816 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5336961) 67108864, degreeTerms% "06305 1;06311 -1;16565 -1;17337 -1;18658 -1;19633 -1;18725 -1;19744 -1;22983 -1;23347 -1;22208 -1;24343 -1;25893 -1;26870 -1;26301 -1;27085 -1;30553 -1;31055 -1;25159 -1;25368 -1;28333 -1;29009 -1;28555 -1;29228 -1;31441 -1;31807 -1;32185 -1;32676 -1;33147 -1;33291 -1;33364 -1;33504 -1;33648 -1;33817 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06311 R004.1464;16565 R004.1465;17337 R004.1466;18658 R004.1467;19633 R004.1468;18725 R004.1469;19744 R004.1470;22983 R004.1471;23347 R004.1472;22208 R004.1473;24343 R004.1474;25893 R004.1475;26870 R004.1476;26301 R004.1477;27085 R004.1478;30553 R004.1479;31055 R004.1480;25159 R004.1481;25368 R004.1533;28333 R004.1483;29009 R004.1534;28555 R004.1485;29228 R004.1486;31441 R004.1487;31807 R004.1488;32185 R004.1489;32676 R004.1490;33147 R004.1491;33291 R004.1492;33364 R004.1493;33504 R004.1494;33648 R004.1495;33817 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-187379) 67108864, degreeTerms% "06305 1;06310 -1;16939 -1;17337 -1;19449 -1;19633 -1;19524 -1;19744 -1;23257 -1;23347 -1;24222 -1;24343 -1;26617 -1;26870 -1;26995 -1;27085 -1;30992 -1;31055 -1;24891 -1;25368 -1;27818 -1;29009 -1;29096 -1;29228 -1;31741 -1;31807 -1;32610 -1;32676 -1;33213 -1;33291 -1;33426 -1;33504 -1;33726 -1;33817 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06310 R004.1464;16939 R004.1497;17337 R004.1466;19449 R004.1498;19633 R004.1468;19524 R004.1499;19744 R004.1470;23257 R004.1500;23347 R004.1472;24222 R004.1501;24343 R004.1474;26617 R004.1502;26870 R004.1476;26995 R004.1503;27085 R004.1478;30992 R004.1504;31055 R004.1480;24891 R004.1505;25368 R004.1533;27818 R004.1506;29009 R004.1534;29096 R004.1507;29228 R004.1486;31741 R004.1508;31807 R004.1488;32610 R004.1509;32676 R004.1490;33213 R004.1510;33291 R004.1492;33426 R004.1511;33504 R004.1494;33726 R004.1512;33817 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3941663) 67108864, degreeTerms% "06305 1;06309 -1;18031 -1;18658 -1;19449 -1;19633 -1;22727 -1;22983 -1;23257 -1;23347 -1;24771 -1;25893 -1;26617 -1;26870 -1;30499 -1;30553 -1;30992 -1;31055 -1;27471 -1;28333 -1;27818 -1;29009 -1;31384 -1;31441 -1;31741 -1;31807 -1;33105 -1;33147 -1;33213 -1;33291 -1;33570 -1;33648 -1;33726 -1;33817 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06309 R004.1464;18031 R004.1513;18658 R004.1467;19449 R004.1498;19633 R004.1468;22727 R004.1514;22983 R004.1471;23257 R004.1500;23347 R004.1472;24771 R004.1515;25893 R004.1475;26617 R004.1502;26870 R004.1476;30499 R004.1516;30553 R004.1479;30992 R004.1504;31055 R004.1480;27471 R004.1517;28333 R004.1483;27818 R004.1506;29009 R004.1534;31384 R004.1518;31441 R004.1487;31741 R004.1508;31807 R004.1488;33105 R004.1519;33147 R004.1491;33213 R004.1510;33291 R004.1492;33570 R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-974179) 33554432, degreeTerms% "06305 1;06308 -1;18450 -1;18725 -1;19524 -1;19744 -1;22727 -1;22983 -1;23257 -1;23347 -1;26083 -1;26301 -1;26995 -1;27085 -1;30499 -1;30553 -1;30992 -1;31055 -1;28445 -1;28555 -1;29096 -1;29228 -1;31384 -1;31441 -1;31741 -1;31807 -1;33326 -1;33364 -1;33426 -1;33504 -1;33570 -1;33648 -1;33726 -1;33817 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06308 R004.1464;18450 R004.1521;18725 R004.1469;19524 R004.1499;19744 R004.1470;22727 R004.1514;22983 R004.1471;23257 R004.1500;23347 R004.1472;26083 R004.1522;26301 R004.1477;26995 R004.1503;27085 R004.1478;30499 R004.1516;30553 R004.1479;30992 R004.1504;31055 R004.1480;28445 R004.1523;28555 R004.1485;29096 R004.1507;29228 R004.1486;31384 R004.1518;31441 R004.1487;31741 R004.1508;31807 R004.1488;33326 R004.1524;33364 R004.1493;33426 R004.1511;33504 R004.1494;33570 R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-198047) 4194304, degreeTerms% "06305 1;06307 -1;21815 -1;22208 -1;24222 -1;24343 -1;24771 -1;25893 -1;26617 -1;26870 -1;26083 -1;26301 -1;26995 -1;27085 -1;30499 -1;30553 -1;30992 -1;31055 -1;32145 -1;32185 -1;32610 -1;32676 -1;33105 -1;33147 -1;33213 -1;33291 -1;33326 -1;33364 -1;33426 -1;33504 -1;33570 -1;33648 -1;33726 -1;33817 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06307 R004.1464;21815 R004.1525;22208 R004.1473;24222 R004.1501;24343 R004.1474;24771 R004.1515;25893 R004.1475;26617 R004.1502;26870 R004.1476;26083 R004.1522;26301 R004.1477;26995 R004.1503;27085 R004.1478;30499 R004.1516;30553 R004.1479;30992 R004.1504;31055 R004.1480;32145 R004.1526;32185 R004.1489;32610 R004.1509;32676 R004.1490;33105 R004.1519;33147 R004.1491;33213 R004.1510;33291 R004.1492;33326 R004.1524;33364 R004.1493;33426 R004.1511;33504 R004.1494;33570 R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06305 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (43727) 8388608, degreeTerms% "06305 1;06306 -1;24678 -1;25159 -1;24891 -1;25368 -1;27471 -1;28333 -1;27818 -1;29009 -1;28445 -1;28555 -1;29096 -1;29228 -1;31384 -1;31441 -1;31741 -1;31807 -1;32145 -1;32185 -1;32610 -1;32676 -1;33105 -1;33147 -1;33213 -1;33291 -1;33326 -1;33364 -1;33426 -1;33504 -1;33570 -1;33648 -1;33726 -1;33817 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06306 R004.1464;24678 R004.1527;25159 R004.1481;24891 R004.1505;25368 R004.1533;27471 R004.1517;28333 R004.1483;27818 R004.1506;29009 R004.1534;28445 R004.1523;28555 R004.1485;29096 R004.1507;29228 R004.1486;31384 R004.1518;31441 R004.1487;31741 R004.1508;31807 R004.1488;32145 R004.1526;32185 R004.1489;32610 R004.1509;32676 R004.1490;33105 R004.1519;33147 R004.1491;33213 R004.1510;33291 R004.1492;33326 R004.1524;33364 R004.1493;33426 R004.1511;33504 R004.1494;33570 R004.1520;33648 R004.1495;33726 R004.1512;33817 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8374455) 67108864, degreeTerms% "06312 1;06318 -1;16566 -1;17338 -1;18661 -1;19635 -1;18724 -1;19743 -1;22984 -1;23348 -1;22209 -1;24345 -1;25897 -1;26873 -1;26299 -1;27084 -1;30554 -1;31056 -1;25160 -1;25382 -1;28334 -1;29025 -1;28554 -1;29227 -1;31442 -1;31808 -1;32186 -1;32677 -1;33148 -1;33292 -1;33363 -1;33505 -1;33649 -1;33818 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06318 R004.1464;16566 R004.1465;17338 R004.1466;18661 R004.1467;19635 R004.1468;18724 R004.1469;19743 R004.1470;22984 R004.1471;23348 R004.1472;22209 R004.1473;24345 R004.1474;25897 R004.1475;26873 R004.1476;26299 R004.1477;27084 R004.1478;30554 R004.1479;31056 R004.1480;25160 R004.1481;25382 R004.1482;28334 R004.1483;29025 R004.1484;28554 R004.1485;29227 R004.1486;31442 R004.1487;31808 R004.1488;32186 R004.1489;32677 R004.1490;33148 R004.1491;33292 R004.1492;33363 R004.1493;33505 R004.1494;33649 R004.1495;33818 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-205197) 2097152, degreeTerms% "06312 1;06317 -1;16946 -1;17338 -1;19450 -1;19635 -1;19523 -1;19743 -1;23258 -1;23348 -1;24223 -1;24345 -1;26620 -1;26873 -1;26994 -1;27084 -1;30993 -1;31056 -1;24906 -1;25382 -1;27835 -1;29025 -1;29095 -1;29227 -1;31742 -1;31808 -1;32611 -1;32677 -1;33214 -1;33292 -1;33427 -1;33505 -1;33727 -1;33818 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06317 R004.1464;16946 R004.1497;17338 R004.1466;19450 R004.1498;19635 R004.1468;19523 R004.1499;19743 R004.1470;23258 R004.1500;23348 R004.1472;24223 R004.1536;24345 R004.1474;26620 R004.1502;26873 R004.1476;26994 R004.1530;27084 R004.1478;30993 R004.1504;31056 R004.1480;24906 R004.1505;25382 R004.1482;27835 R004.1506;29025 R004.1484;29095 R004.1507;29227 R004.1486;31742 R004.1508;31808 R004.1488;32611 R004.1509;32677 R004.1490;33214 R004.1510;33292 R004.1492;33427 R004.1511;33505 R004.1494;33727 R004.1512;33818 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3897369) 33554432, degreeTerms% "06312 1;06316 -1;18051 -1;18661 -1;19450 -1;19635 -1;22728 -1;22984 -1;23258 -1;23348 -1;24799 -1;25897 -1;26620 -1;26873 -1;30500 -1;30554 -1;30993 -1;31056 -1;27501 -1;28334 -1;27835 -1;29025 -1;31385 -1;31442 -1;31742 -1;31808 -1;33106 -1;33148 -1;33214 -1;33292 -1;33571 -1;33649 -1;33727 -1;33818 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06316 R004.1464;18051 R004.1513;18661 R004.1467;19450 R004.1498;19635 R004.1468;22728 R004.1514;22984 R004.1471;23258 R004.1500;23348 R004.1472;24799 R004.1515;25897 R004.1475;26620 R004.1502;26873 R004.1476;30500 R004.1516;30554 R004.1479;30993 R004.1504;31056 R004.1480;27501 R004.1517;28334 R004.1483;27835 R004.1506;29025 R004.1484;31385 R004.1518;31442 R004.1487;31742 R004.1508;31808 R004.1488;33106 R004.1519;33148 R004.1491;33214 R004.1510;33292 R004.1492;33571 R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4161589) 67108864, degreeTerms% "06312 1;06315 -1;18447 -1;18724 -1;19523 -1;19743 -1;22728 -1;22984 -1;23258 -1;23348 -1;26079 -1;26299 -1;26994 -1;27084 -1;30500 -1;30554 -1;30993 -1;31056 -1;28444 -1;28554 -1;29095 -1;29227 -1;31385 -1;31442 -1;31742 -1;31808 -1;33325 -1;33363 -1;33427 -1;33505 -1;33571 -1;33649 -1;33727 -1;33818 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06315 R004.1464;18447 R004.1521;18724 R004.1469;19523 R004.1499;19743 R004.1470;22728 R004.1514;22984 R004.1471;23258 R004.1500;23348 R004.1472;26079 R004.1522;26299 R004.1477;26994 R004.1530;27084 R004.1478;30500 R004.1516;30554 R004.1479;30993 R004.1504;31056 R004.1480;28444 R004.1523;28554 R004.1485;29095 R004.1507;29227 R004.1486;31385 R004.1518;31442 R004.1487;31742 R004.1508;31808 R004.1488;33325 R004.1524;33363 R004.1493;33427 R004.1511;33505 R004.1494;33571 R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-13841261) 67108864, degreeTerms% "06312 1;06314 -1;21816 -1;22209 -1;24223 -1;24345 -1;24799 -1;25897 -1;26620 -1;26873 -1;26079 -1;26299 -1;26994 -1;27084 -1;30500 -1;30554 -1;30993 -1;31056 -1;32146 -1;32186 -1;32611 -1;32677 -1;33106 -1;33148 -1;33214 -1;33292 -1;33325 -1;33363 -1;33427 -1;33505 -1;33571 -1;33649 -1;33727 -1;33818 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06314 R004.1464;21816 R004.1525;22209 R004.1473;24223 R004.1536;24345 R004.1474;24799 R004.1515;25897 R004.1475;26620 R004.1502;26873 R004.1476;26079 R004.1522;26299 R004.1477;26994 R004.1530;27084 R004.1478;30500 R004.1516;30554 R004.1479;30993 R004.1504;31056 R004.1480;32146 R004.1526;32186 R004.1489;32611 R004.1509;32677 R004.1490;33106 R004.1519;33148 R004.1491;33214 R004.1510;33292 R004.1492;33325 R004.1524;33363 R004.1493;33427 R004.1511;33505 R004.1494;33571 R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06312 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4406017) 33554432, degreeTerms% "06312 1;06313 -1;24685 -1;25160 -1;24906 -1;25382 -1;27501 -1;28334 -1;27835 -1;29025 -1;28444 -1;28554 -1;29095 -1;29227 -1;31385 -1;31442 -1;31742 -1;31808 -1;32146 -1;32186 -1;32611 -1;32677 -1;33106 -1;33148 -1;33214 -1;33292 -1;33325 -1;33363 -1;33427 -1;33505 -1;33571 -1;33649 -1;33727 -1;33818 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06313 R004.1464;24685 R004.1527;25160 R004.1481;24906 R004.1505;25382 R004.1482;27501 R004.1517;28334 R004.1483;27835 R004.1506;29025 R004.1484;28444 R004.1523;28554 R004.1485;29095 R004.1507;29227 R004.1486;31385 R004.1518;31442 R004.1487;31742 R004.1508;31808 R004.1488;32146 R004.1526;32186 R004.1489;32611 R004.1509;32677 R004.1490;33106 R004.1519;33148 R004.1491;33214 R004.1510;33292 R004.1492;33325 R004.1524;33363 R004.1493;33427 R004.1511;33505 R004.1494;33571 R004.1520;33649 R004.1495;33727 R004.1512;33818 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-29131) 8388608, degreeTerms% "06319 1;06325 -1;16567 -1;17339 -1;18662 -1;19636 -1;18726 -1;19745 -1;22985 -1;23349 -1;22206 -1;24344 -1;25896 -1;26872 -1;26300 -1;27086 -1;30555 -1;31057 -1;25161 -1;25383 -1;28335 -1;29026 -1;28556 -1;29229 -1;31443 -1;31809 -1;32187 -1;32678 -1;33149 -1;33293 -1;33365 -1;33506 -1;33650 -1;33819 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06325 R004.1464;16567 R004.1465;17339 R004.1466;18662 R004.1467;19636 R004.1468;18726 R004.1469;19745 R004.1470;22985 R004.1471;23349 R004.1472;22206 R004.1473;24344 R004.1474;25896 R004.1475;26872 R004.1476;26300 R004.1477;27086 R004.1478;30555 R004.1479;31057 R004.1480;25161 R004.1481;25383 R004.1482;28335 R004.1483;29026 R004.1484;28556 R004.1485;29229 R004.1486;31443 R004.1487;31809 R004.1488;32187 R004.1489;32678 R004.1490;33149 R004.1491;33293 R004.1492;33365 R004.1493;33506 R004.1494;33650 R004.1495;33819 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2775687) 67108864, degreeTerms% "06319 1;06324 -1;16952 -1;17339 -1;19451 -1;19636 -1;19526 -1;19745 -1;23259 -1;23349 -1;24222 -1;24344 -1;26619 -1;26872 -1;26995 -1;27086 -1;30994 -1;31057 -1;24912 -1;25383 -1;27842 -1;29026 -1;29097 -1;29229 -1;31743 -1;31809 -1;32612 -1;32678 -1;33215 -1;33293 -1;33428 -1;33506 -1;33728 -1;33819 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06324 R004.1464;16952 R004.1497;17339 R004.1466;19451 R004.1498;19636 R004.1468;19526 R004.1499;19745 R004.1470;23259 R004.1500;23349 R004.1472;24222 R004.1536;24344 R004.1474;26619 R004.1502;26872 R004.1476;26995 R004.1530;27086 R004.1478;30994 R004.1504;31057 R004.1480;24912 R004.1505;25383 R004.1482;27842 R004.1506;29026 R004.1484;29097 R004.1507;29229 R004.1486;31743 R004.1508;31809 R004.1488;32612 R004.1509;32678 R004.1490;33215 R004.1510;33293 R004.1492;33428 R004.1511;33506 R004.1494;33728 R004.1512;33819 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3383135) 67108864, degreeTerms% "06319 1;06323 -1;18050 -1;18662 -1;19451 -1;19636 -1;22729 -1;22985 -1;23259 -1;23349 -1;24793 -1;25896 -1;26619 -1;26872 -1;30501 -1;30555 -1;30994 -1;31057 -1;27497 -1;28335 -1;27842 -1;29026 -1;31386 -1;31443 -1;31743 -1;31809 -1;33107 -1;33149 -1;33215 -1;33293 -1;33572 -1;33650 -1;33728 -1;33819 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06323 R004.1464;18050 R004.1513;18662 R004.1467;19451 R004.1498;19636 R004.1468;22729 R004.1514;22985 R004.1471;23259 R004.1500;23349 R004.1472;24793 R004.1515;25896 R004.1475;26619 R004.1502;26872 R004.1476;30501 R004.1516;30555 R004.1479;30994 R004.1504;31057 R004.1480;27497 R004.1517;28335 R004.1483;27842 R004.1506;29026 R004.1484;31386 R004.1518;31443 R004.1487;31743 R004.1508;31809 R004.1488;33107 R004.1519;33149 R004.1491;33215 R004.1510;33293 R004.1492;33572 R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4340923) 67108864, degreeTerms% "06319 1;06322 -1;18451 -1;18726 -1;19526 -1;19745 -1;22729 -1;22985 -1;23259 -1;23349 -1;26082 -1;26300 -1;26995 -1;27086 -1;30501 -1;30555 -1;30994 -1;31057 -1;28446 -1;28556 -1;29097 -1;29229 -1;31386 -1;31443 -1;31743 -1;31809 -1;33327 -1;33365 -1;33428 -1;33506 -1;33572 -1;33650 -1;33728 -1;33819 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06322 R004.1464;18451 R004.1521;18726 R004.1469;19526 R004.1499;19745 R004.1470;22729 R004.1514;22985 R004.1471;23259 R004.1500;23349 R004.1472;26082 R004.1522;26300 R004.1477;26995 R004.1530;27086 R004.1478;30501 R004.1516;30555 R004.1479;30994 R004.1504;31057 R004.1480;28446 R004.1523;28556 R004.1485;29097 R004.1507;29229 R004.1486;31386 R004.1518;31443 R004.1487;31743 R004.1508;31809 R004.1488;33327 R004.1524;33365 R004.1493;33428 R004.1511;33506 R004.1494;33572 R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-824141) 67108864, degreeTerms% "06319 1;06321 -1;21809 -1;22206 -1;24222 -1;24344 -1;24793 -1;25896 -1;26619 -1;26872 -1;26082 -1;26300 -1;26995 -1;27086 -1;30501 -1;30555 -1;30994 -1;31057 -1;32131 -1;32187 -1;32612 -1;32678 -1;33107 -1;33149 -1;33215 -1;33293 -1;33327 -1;33365 -1;33428 -1;33506 -1;33572 -1;33650 -1;33728 -1;33819 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06321 R004.1464;21809 R004.1537;22206 R004.1473;24222 R004.1536;24344 R004.1474;24793 R004.1515;25896 R004.1475;26619 R004.1502;26872 R004.1476;26082 R004.1522;26300 R004.1477;26995 R004.1530;27086 R004.1478;30501 R004.1516;30555 R004.1479;30994 R004.1504;31057 R004.1480;32131 R004.1535;32187 R004.1489;32612 R004.1509;32678 R004.1490;33107 R004.1519;33149 R004.1491;33215 R004.1510;33293 R004.1492;33327 R004.1524;33365 R004.1493;33428 R004.1511;33506 R004.1494;33572 R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06319 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5510677) 33554432, degreeTerms% "06319 1;06320 -1;24691 -1;25161 -1;24912 -1;25383 -1;27497 -1;28335 -1;27842 -1;29026 -1;28446 -1;28556 -1;29097 -1;29229 -1;31386 -1;31443 -1;31743 -1;31809 -1;32131 -1;32187 -1;32612 -1;32678 -1;33107 -1;33149 -1;33215 -1;33293 -1;33327 -1;33365 -1;33428 -1;33506 -1;33572 -1;33650 -1;33728 -1;33819 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06320 R004.1464;24691 R004.1527;25161 R004.1481;24912 R004.1505;25383 R004.1482;27497 R004.1517;28335 R004.1483;27842 R004.1506;29026 R004.1484;28446 R004.1523;28556 R004.1485;29097 R004.1507;29229 R004.1486;31386 R004.1518;31443 R004.1487;31743 R004.1508;31809 R004.1488;32131 R004.1535;32187 R004.1489;32612 R004.1509;32678 R004.1490;33107 R004.1519;33149 R004.1491;33215 R004.1510;33293 R004.1492;33327 R004.1524;33365 R004.1493;33428 R004.1511;33506 R004.1494;33572 R004.1520;33650 R004.1495;33728 R004.1512;33819 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2647123) 67108864, degreeTerms% "06326 1;06332 -1;16568 -1;17340 -1;18659 -1;19638 -1;18725 -1;19746 -1;22986 -1;23351 -1;22210 -1;24346 -1;25895 -1;26875 -1;26301 -1;27089 -1;30556 -1;31058 -1;25163 -1;25385 -1;28338 -1;29029 -1;28559 -1;29232 -1;31444 -1;31810 -1;32188 -1;32679 -1;33150 -1;33294 -1;33366 -1;33507 -1;33651 -1;33820 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06332 R004.1464;16568 R004.1465;17340 R004.1466;18659 R004.1467;19638 R004.1468;18725 R004.1528;19746 R004.1470;22986 R004.1471;23351 R004.1472;22210 R004.1473;24346 R004.1474;25895 R004.1475;26875 R004.1476;26301 R004.1529;27089 R004.1478;30556 R004.1479;31058 R004.1480;25163 R004.1481;25385 R004.1482;28338 R004.1483;29029 R004.1484;28559 R004.1485;29232 R004.1486;31444 R004.1487;31810 R004.1488;32188 R004.1489;32679 R004.1490;33150 R004.1491;33294 R004.1492;33366 R004.1493;33507 R004.1494;33651 R004.1495;33820 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2490515) 67108864, degreeTerms% "06326 1;06331 -1;16967 -1;17340 -1;19452 -1;19638 -1;19527 -1;19746 -1;23260 -1;23351 -1;24224 -1;24346 -1;26622 -1;26875 -1;26997 -1;27089 -1;30995 -1;31058 -1;24923 -1;25385 -1;27856 -1;29029 -1;29100 -1;29232 -1;31747 -1;31810 -1;32613 -1;32679 -1;33216 -1;33294 -1;33429 -1;33507 -1;33729 -1;33820 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06331 R004.1464;16967 R004.1497;17340 R004.1466;19452 R004.1498;19638 R004.1468;19527 R004.1499;19746 R004.1470;23260 R004.1500;23351 R004.1472;24224 R004.1501;24346 R004.1474;26622 R004.1502;26875 R004.1476;26997 R004.1530;27089 R004.1478;30995 R004.1504;31058 R004.1480;24923 R004.1505;25385 R004.1482;27856 R004.1506;29029 R004.1484;29100 R004.1507;29232 R004.1486;31747 R004.1508;31810 R004.1488;32613 R004.1509;32679 R004.1490;33216 R004.1510;33294 R004.1492;33429 R004.1511;33507 R004.1494;33729 R004.1512;33820 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-304641) 67108864, degreeTerms% "06326 1;06330 -1;18037 -1;18659 -1;19452 -1;19638 -1;22730 -1;22986 -1;23260 -1;23351 -1;24778 -1;25895 -1;26622 -1;26875 -1;30502 -1;30556 -1;30995 -1;31058 -1;27492 -1;28338 -1;27856 -1;29029 -1;31390 -1;31444 -1;31747 -1;31810 -1;33108 -1;33150 -1;33216 -1;33294 -1;33573 -1;33651 -1;33729 -1;33820 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06330 R004.1464;18037 R004.1513;18659 R004.1467;19452 R004.1498;19638 R004.1468;22730 R004.1514;22986 R004.1471;23260 R004.1500;23351 R004.1472;24778 R004.1515;25895 R004.1475;26622 R004.1502;26875 R004.1476;30502 R004.1516;30556 R004.1479;30995 R004.1504;31058 R004.1480;27492 R004.1517;28338 R004.1483;27856 R004.1506;29029 R004.1484;31390 R004.1518;31444 R004.1487;31747 R004.1508;31810 R004.1488;33108 R004.1519;33150 R004.1491;33216 R004.1510;33294 R004.1492;33573 R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-887119) 16777216, degreeTerms% "06326 1;06329 -1;18448 -1;18725 -1;19527 -1;19746 -1;22730 -1;22986 -1;23260 -1;23351 -1;26081 -1;26301 -1;26997 -1;27089 -1;30502 -1;30556 -1;30995 -1;31058 -1;28449 -1;28559 -1;29100 -1;29232 -1;31390 -1;31444 -1;31747 -1;31810 -1;33328 -1;33366 -1;33429 -1;33507 -1;33573 -1;33651 -1;33729 -1;33820 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06329 R004.1464;18448 R004.1521;18725 R004.1528;19527 R004.1499;19746 R004.1470;22730 R004.1514;22986 R004.1471;23260 R004.1500;23351 R004.1472;26081 R004.1522;26301 R004.1529;26997 R004.1530;27089 R004.1478;30502 R004.1516;30556 R004.1479;30995 R004.1504;31058 R004.1480;28449 R004.1523;28559 R004.1485;29100 R004.1507;29232 R004.1486;31390 R004.1518;31444 R004.1487;31747 R004.1508;31810 R004.1488;33328 R004.1524;33366 R004.1493;33429 R004.1511;33507 R004.1494;33573 R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2292363) 67108864, degreeTerms% "06326 1;06328 -1;21817 -1;22210 -1;24224 -1;24346 -1;24778 -1;25895 -1;26622 -1;26875 -1;26081 -1;26301 -1;26997 -1;27089 -1;30502 -1;30556 -1;30995 -1;31058 -1;32147 -1;32188 -1;32613 -1;32679 -1;33108 -1;33150 -1;33216 -1;33294 -1;33328 -1;33366 -1;33429 -1;33507 -1;33573 -1;33651 -1;33729 -1;33820 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06328 R004.1464;21817 R004.1525;22210 R004.1473;24224 R004.1501;24346 R004.1474;24778 R004.1515;25895 R004.1475;26622 R004.1502;26875 R004.1476;26081 R004.1522;26301 R004.1529;26997 R004.1530;27089 R004.1478;30502 R004.1516;30556 R004.1479;30995 R004.1504;31058 R004.1480;32147 R004.1526;32188 R004.1489;32613 R004.1509;32679 R004.1490;33108 R004.1519;33150 R004.1491;33216 R004.1510;33294 R004.1492;33328 R004.1524;33366 R004.1493;33429 R004.1511;33507 R004.1494;33573 R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06326 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5029321) 67108864, degreeTerms% "06326 1;06327 -1;24700 -1;25163 -1;24923 -1;25385 -1;27492 -1;28338 -1;27856 -1;29029 -1;28449 -1;28559 -1;29100 -1;29232 -1;31390 -1;31444 -1;31747 -1;31810 -1;32147 -1;32188 -1;32613 -1;32679 -1;33108 -1;33150 -1;33216 -1;33294 -1;33328 -1;33366 -1;33429 -1;33507 -1;33573 -1;33651 -1;33729 -1;33820 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06327 R004.1464;24700 R004.1527;25163 R004.1481;24923 R004.1505;25385 R004.1482;27492 R004.1517;28338 R004.1483;27856 R004.1506;29029 R004.1484;28449 R004.1523;28559 R004.1485;29100 R004.1507;29232 R004.1486;31390 R004.1518;31444 R004.1487;31747 R004.1508;31810 R004.1488;32147 R004.1526;32188 R004.1489;32613 R004.1509;32679 R004.1490;33108 R004.1519;33150 R004.1491;33216 R004.1510;33294 R004.1492;33328 R004.1524;33366 R004.1493;33429 R004.1511;33507 R004.1494;33573 R004.1520;33651 R004.1495;33729 R004.1512;33820 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-641303) 16777216, degreeTerms% "02555 1;02557 -1;06339 -1;07715 -1;09616 -1;10415 -1;10379 -1;11120 -1;13463 -1;13831 -1;12519 -1;12833 -1;12832 -1;13625 -1;14650 -1;14724 -1;14721 -1;15047 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02557 P000.0000;06339 P000.0001;09616 P003.1154;07715 P000.0003;10415 P000.0004;12519 P000.0005;12832 R004.1538;12833 P000.0007;13625 P000.0008;10379 P000.0009;13463 P000.0045;11120 P000.0011;13831 P000.0012;14650 P003.1155;14721 P000.0014;14724 P000.0015;15047 P000.0016"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1940101) 67108864, degreeTerms% "02555 1;02561 -1;05494 -1;07715 -1;07629 -1;10415 -1;09859 -1;11120 -1;13031 -1;13831 -1;09615 -1;12833 -1;10413 -1;13625 -1;13459 -1;14724 -1;13827 -1;15047 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02561 P000.0000;05494 P000.0029;07629 P000.0026;09615 P000.0030;10413 P000.0028;07715 P000.0003;10415 P000.0004;12833 P000.0007;13625 P000.0008;09859 P000.0019;13031 P000.0020;13459 P000.0023;13827 P000.0024;11120 P000.0011;13831 P000.0012;14724 P000.0015;15047 P000.0016"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2628495) 67108864, degreeTerms% "02555 1;02562 -1;05493 -1;09616 -1;07629 -1;10415 -1;09857 -1;13463 -1;13031 -1;13831 -1;07712 -1;12832 -1;10413 -1;13625 -1;11116 -1;14721 -1;13827 -1;15047 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02562 P000.0035;05493 P000.0025;07629 P000.0026;07712 R004.1539;10413 P000.0028;09616 P003.1154;10415 P000.0004;12832 R004.1538;13625 P000.0008;09857 P000.0018;13031 P000.0020;11116 P000.0022;13827 P000.0024;13463 P000.0045;13831 P000.0012;14721 P000.0014;15047 P000.0016"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-984611) 67108864, degreeTerms% "02555 1;02556 -1;08298 -1;10379 -1;09859 -1;11120 -1;09857 -1;13463 -1;13031 -1;13831 -1;10374 -1;14650 -1;13459 -1;14724 -1;11116 -1;14721 -1;13827 -1;15047 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02556 P000.0000;08298 P000.0017;09857 P000.0018;09859 P000.0019;13031 P000.0020;10374 P000.0021;11116 P000.0022;13459 P000.0023;13827 P000.0024;10379 P000.0009;13463 P000.0045;11120 P000.0011;13831 P000.0012;14650 P003.1155;14721 P000.0014;14724 P000.0015;15047 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02555 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1225137) 67108864, degreeTerms% "02555 1;02558 -1;06335 -1;12519 -1;09615 -1;12833 -1;07712 -1;12832 -1;10413 -1;13625 -1;10374 -1;14650 -1;13459 -1;14724 -1;11116 -1;14721 -1;13827 -1;15047 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02558 P000.0000;06335 P000.0032;07712 R004.1539;09615 P000.0030;10413 P000.0028;12519 P000.0005;12832 R004.1538;12833 P000.0007;13625 P000.0008;10374 P000.0021;11116 P000.0022;13459 P000.0023;13827 P000.0024;14650 P003.1155;14721 P000.0014;14724 P000.0015;15047 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-731511) 16777216, degreeTerms% "06333 1;06339 -1;16569 -1;17341 -1;18663 -1;19639 -1;18730 -1;19751 -1;22989 -1;23352 -1;22220 -1;24348 -1;25899 -1;26877 -1;26312 -1;27103 -1;30575 -1;31085 -1;25177 -1;25362 -1;28346 -1;29003 -1;28573 -1;29254 -1;31463 -1;31837 -1;32200 -1;32698 -1;33151 -1;33295 -1;33367 -1;33508 -1;33652 -1;33821 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06339 R004.1464;16569 R004.1465;17341 R004.1466;18663 R004.1467;19639 R004.1468;18730 R004.1469;19751 R004.1470;22989 R004.1471;23352 R004.1472;22220 R004.1473;24348 R004.1474;25899 R004.1475;26877 R004.1476;26312 R004.1477;27103 R004.1478;30575 R004.1479;31085 R004.1480;25177 R004.1481;25362 R004.1533;28346 R004.1483;29003 R004.1534;28573 R004.1485;29254 R004.1486;31463 R004.1487;31837 R004.1488;32200 R004.1489;32698 R004.1490;33151 R004.1491;33295 R004.1492;33367 R004.1540;33508 R004.1494;33652 R004.1495;33821 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3217935) 67108864, degreeTerms% "06333 1;06338 -1;16933 -1;17341 -1;19453 -1;19639 -1;19535 -1;19751 -1;23262 -1;23352 -1;24225 -1;24348 -1;26624 -1;26877 -1;27005 -1;27103 -1;31001 -1;31085 -1;24886 -1;25362 -1;27813 -1;29003 -1;29122 -1;29254 -1;31753 -1;31837 -1;32632 -1;32698 -1;33217 -1;33295 -1;33430 -1;33508 -1;33730 -1;33821 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06338 R004.1464;16933 R004.1497;17341 R004.1466;19453 R004.1498;19639 R004.1468;19535 R004.1499;19751 R004.1470;23262 R004.1500;23352 R004.1472;24225 R004.1501;24348 R004.1474;26624 R004.1502;26877 R004.1476;27005 R004.1503;27103 R004.1478;31001 R004.1504;31085 R004.1480;24886 R004.1505;25362 R004.1533;27813 R004.1506;29003 R004.1534;29122 R004.1507;29254 R004.1486;31753 R004.1508;31837 R004.1488;32632 R004.1509;32698 R004.1490;33217 R004.1510;33295 R004.1492;33430 R004.1511;33508 R004.1494;33730 R004.1512;33821 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-121817) 4194304, degreeTerms% "06333 1;06337 -1;18027 -1;18663 -1;19453 -1;19639 -1;22733 -1;22989 -1;23262 -1;23352 -1;24765 -1;25899 -1;26624 -1;26877 -1;30503 -1;30575 -1;31001 -1;31085 -1;27465 -1;28346 -1;27813 -1;29003 -1;31391 -1;31463 -1;31753 -1;31837 -1;33109 -1;33151 -1;33217 -1;33295 -1;33574 -1;33652 -1;33730 -1;33821 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06337 R004.1464;18027 R004.1513;18663 R004.1467;19453 R004.1498;19639 R004.1468;22733 R004.1514;22989 R004.1471;23262 R004.1500;23352 R004.1472;24765 R004.1515;25899 R004.1475;26624 R004.1502;26877 R004.1476;30503 R004.1516;30575 R004.1479;31001 R004.1504;31085 R004.1480;27465 R004.1517;28346 R004.1483;27813 R004.1506;29003 R004.1534;31391 R004.1518;31463 R004.1487;31753 R004.1508;31837 R004.1488;33109 R004.1519;33151 R004.1491;33217 R004.1510;33295 R004.1492;33574 R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-486831) 16777216, degreeTerms% "06333 1;06336 -1;18464 -1;18730 -1;19535 -1;19751 -1;22733 -1;22989 -1;23262 -1;23352 -1;26103 -1;26312 -1;27005 -1;27103 -1;30503 -1;30575 -1;31001 -1;31085 -1;28463 -1;28573 -1;29122 -1;29254 -1;31391 -1;31463 -1;31753 -1;31837 -1;33329 -1;33367 -1;33430 -1;33508 -1;33574 -1;33652 -1;33730 -1;33821 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06336 R004.1464;18464 R004.1521;18730 R004.1469;19535 R004.1499;19751 R004.1470;22733 R004.1514;22989 R004.1471;23262 R004.1500;23352 R004.1472;26103 R004.1522;26312 R004.1477;27005 R004.1503;27103 R004.1478;30503 R004.1516;30575 R004.1479;31001 R004.1504;31085 R004.1480;28463 R004.1523;28573 R004.1485;29122 R004.1507;29254 R004.1486;31391 R004.1518;31463 R004.1487;31753 R004.1508;31837 R004.1488;33329 R004.1541;33367 R004.1540;33430 R004.1511;33508 R004.1494;33574 R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-850699) 33554432, degreeTerms% "06333 1;06335 -1;21818 -1;22220 -1;24225 -1;24348 -1;24765 -1;25899 -1;26624 -1;26877 -1;26103 -1;26312 -1;27005 -1;27103 -1;30503 -1;30575 -1;31001 -1;31085 -1;32151 -1;32200 -1;32632 -1;32698 -1;33109 -1;33151 -1;33217 -1;33295 -1;33329 -1;33367 -1;33430 -1;33508 -1;33574 -1;33652 -1;33730 -1;33821 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06335 R004.1464;21818 R004.1525;22220 R004.1473;24225 R004.1501;24348 R004.1474;24765 R004.1515;25899 R004.1475;26624 R004.1502;26877 R004.1476;26103 R004.1522;26312 R004.1477;27005 R004.1503;27103 R004.1478;30503 R004.1516;30575 R004.1479;31001 R004.1504;31085 R004.1480;32151 R004.1535;32200 R004.1489;32632 R004.1509;32698 R004.1490;33109 R004.1519;33151 R004.1491;33217 R004.1510;33295 R004.1492;33329 R004.1541;33367 R004.1540;33430 R004.1511;33508 R004.1494;33574 R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06333 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-594961) 16777216, degreeTerms% "06333 1;06334 -1;24675 -1;25177 -1;24886 -1;25362 -1;27465 -1;28346 -1;27813 -1;29003 -1;28463 -1;28573 -1;29122 -1;29254 -1;31391 -1;31463 -1;31753 -1;31837 -1;32151 -1;32200 -1;32632 -1;32698 -1;33109 -1;33151 -1;33217 -1;33295 -1;33329 -1;33367 -1;33430 -1;33508 -1;33574 -1;33652 -1;33730 -1;33821 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06334 R004.1464;24675 R004.1527;25177 R004.1481;24886 R004.1505;25362 R004.1533;27465 R004.1517;28346 R004.1483;27813 R004.1506;29003 R004.1534;28463 R004.1523;28573 R004.1485;29122 R004.1507;29254 R004.1486;31391 R004.1518;31463 R004.1487;31753 R004.1508;31837 R004.1488;32151 R004.1535;32200 R004.1489;32632 R004.1509;32698 R004.1490;33109 R004.1519;33151 R004.1491;33217 R004.1510;33295 R004.1492;33329 R004.1541;33367 R004.1540;33430 R004.1511;33508 R004.1494;33574 R004.1520;33652 R004.1495;33730 R004.1512;33821 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-26313) 1048576, degreeTerms% "02592 1;02595 -1;06346 -1;07721 -1;09649 -1;10436 -1;10365 -1;11087 -1;13470 -1;13844 -1;12532 -1;12846 -1;12857 -1;13645 -1;14657 -1;14731 -1;14774 -1;15060 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02595 P000.0000;06346 P000.0032;07721 P000.0027;09649 P000.0030;10436 P000.0028;12532 P000.0005;12846 P000.0006;12857 R004.1542;13645 P000.0008;10365 P000.0021;11087 P000.0022;13470 P000.0023;13844 P000.0024;14657 P003.1155;14731 P000.0014;14774 P000.0015;15060 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-29891) 33554432, degreeTerms% "02592 1;02604 -1;05508 -1;07721 -1;07641 -1;10436 -1;09810 -1;11087 -1;13039 -1;13844 -1;09634 -1;12846 -1;10455 -1;13645 -1;13506 -1;14731 -1;13882 -1;15060 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02604 P000.0000;05508 P000.0025;07641 P000.0026;07721 P000.0027;10436 P000.0028;09634 P003.1154;10455 P000.0004;12846 P000.0006;13645 P000.0008;09810 P000.0018;13039 P000.0020;11087 P000.0022;13844 P000.0024;13506 P000.0045;13882 P000.0012;14731 P000.0014;15060 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-37199) 33554432, degreeTerms% "02592 1;02599 -1;05528 -1;09649 -1;07641 -1;10436 -1;09878 -1;13470 -1;13039 -1;13844 -1;07744 -1;12857 -1;10455 -1;13645 -1;11157 -1;14774 -1;13882 -1;15060 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02599 P000.0000;05528 P000.0029;07641 P000.0026;09649 P000.0030;10436 P000.0028;07744 R004.1543;10455 P000.0004;12857 R004.1542;13645 P000.0008;09878 P000.0019;13039 P000.0020;13470 P000.0023;13844 P000.0024;11157 P000.0011;13882 P000.0012;14774 P000.0015;15060 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-261573) 16777216, degreeTerms% "02592 1;02593 -1;08250 -1;10365 -1;09810 -1;11087 -1;09878 -1;13470 -1;13039 -1;13844 -1;10388 -1;14657 -1;13506 -1;14731 -1;11157 -1;14774 -1;13882 -1;15060 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02593 P000.0000;08250 P000.0017;09810 P000.0018;09878 P000.0019;13039 P000.0020;10365 P000.0021;11087 P000.0022;13470 P000.0023;13844 P000.0024;10388 P000.0009;13506 P000.0045;11157 P000.0011;13882 P000.0012;14657 P003.1155;14731 P000.0014;14774 P000.0015;15060 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02592 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2328271) 67108864, degreeTerms% "02592 1;02594 -1;06356 -1;12532 -1;09634 -1;12846 -1;07744 -1;12857 -1;10455 -1;13645 -1;10388 -1;14657 -1;13506 -1;14731 -1;11157 -1;14774 -1;13882 -1;15060 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02594 P000.0000;06356 P000.0001;09634 P003.1154;07744 R004.1543;10455 P000.0004;12532 P000.0005;12846 P000.0006;12857 R004.1542;13645 P000.0008;10388 P000.0009;13506 P000.0045;11157 P000.0011;13882 P000.0012;14657 P003.1155;14731 P000.0014;14774 P000.0015;15060 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7607021) 67108864, degreeTerms% "06340 1;06346 -1;16570 -1;17342 -1;18666 -1;19641 -1;18728 -1;19748 -1;22990 -1;23354 -1;22221 -1;24350 -1;25903 -1;26880 -1;26305 -1;27098 -1;30576 -1;31086 -1;25178 -1;25364 -1;28347 -1;29005 -1;28568 -1;29249 -1;31464 -1;31838 -1;32201 -1;32699 -1;33152 -1;33296 -1;33368 -1;33509 -1;33653 -1;33822 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06346 R004.1464;16570 R004.1465;17342 R004.1466;18666 R004.1467;19641 R004.1468;18728 R004.1469;19748 R004.1470;22990 R004.1471;23354 R004.1472;22221 R004.1473;24350 R004.1474;25903 R004.1475;26880 R004.1476;26305 R004.1477;27098 R004.1478;30576 R004.1479;31086 R004.1480;25178 R004.1481;25364 R004.1533;28347 R004.1483;29005 R004.1534;28568 R004.1485;29249 R004.1486;31464 R004.1487;31838 R004.1488;32201 R004.1489;32699 R004.1490;33152 R004.1491;33296 R004.1492;33368 R004.1493;33509 R004.1494;33653 R004.1495;33822 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2936935) 33554432, degreeTerms% "06340 1;06345 -1;16934 -1;17342 -1;19454 -1;19641 -1;19530 -1;19748 -1;23263 -1;23354 -1;24228 -1;24350 -1;26627 -1;26880 -1;27001 -1;27098 -1;31002 -1;31086 -1;24888 -1;25364 -1;27815 -1;29005 -1;29117 -1;29249 -1;31754 -1;31838 -1;32633 -1;32699 -1;33218 -1;33296 -1;33431 -1;33509 -1;33731 -1;33822 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06345 R004.1464;16934 R004.1497;17342 R004.1466;19454 R004.1498;19641 R004.1468;19530 R004.1499;19748 R004.1470;23263 R004.1500;23354 R004.1472;24228 R004.1501;24350 R004.1474;26627 R004.1502;26880 R004.1476;27001 R004.1530;27098 R004.1478;31002 R004.1504;31086 R004.1480;24888 R004.1505;25364 R004.1533;27815 R004.1506;29005 R004.1534;29117 R004.1507;29249 R004.1486;31754 R004.1508;31838 R004.1488;32633 R004.1509;32699 R004.1490;33218 R004.1510;33296 R004.1492;33431 R004.1511;33509 R004.1494;33731 R004.1512;33822 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-346549) 33554432, degreeTerms% "06340 1;06344 -1;18033 -1;18666 -1;19454 -1;19641 -1;22734 -1;22990 -1;23263 -1;23354 -1;24772 -1;25903 -1;26627 -1;26880 -1;30504 -1;30576 -1;31002 -1;31086 -1;27470 -1;28347 -1;27815 -1;29005 -1;31392 -1;31464 -1;31754 -1;31838 -1;33110 -1;33152 -1;33218 -1;33296 -1;33575 -1;33653 -1;33731 -1;33822 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06344 R004.1464;18033 R004.1513;18666 R004.1467;19454 R004.1498;19641 R004.1468;22734 R004.1514;22990 R004.1471;23263 R004.1500;23354 R004.1472;24772 R004.1515;25903 R004.1475;26627 R004.1502;26880 R004.1476;30504 R004.1516;30576 R004.1479;31002 R004.1504;31086 R004.1480;27470 R004.1517;28347 R004.1483;27815 R004.1506;29005 R004.1534;31392 R004.1518;31464 R004.1487;31754 R004.1508;31838 R004.1488;33110 R004.1519;33152 R004.1491;33218 R004.1510;33296 R004.1492;33575 R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4716311) 67108864, degreeTerms% "06340 1;06343 -1;18455 -1;18728 -1;19530 -1;19748 -1;22734 -1;22990 -1;23263 -1;23354 -1;26089 -1;26305 -1;27001 -1;27098 -1;30504 -1;30576 -1;31002 -1;31086 -1;28458 -1;28568 -1;29117 -1;29249 -1;31392 -1;31464 -1;31754 -1;31838 -1;33330 -1;33368 -1;33431 -1;33509 -1;33575 -1;33653 -1;33731 -1;33822 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06343 R004.1464;18455 R004.1521;18728 R004.1469;19530 R004.1499;19748 R004.1470;22734 R004.1514;22990 R004.1471;23263 R004.1500;23354 R004.1472;26089 R004.1522;26305 R004.1477;27001 R004.1530;27098 R004.1478;30504 R004.1516;30576 R004.1479;31002 R004.1504;31086 R004.1480;28458 R004.1523;28568 R004.1485;29117 R004.1507;29249 R004.1486;31392 R004.1518;31464 R004.1487;31754 R004.1508;31838 R004.1488;33330 R004.1524;33368 R004.1493;33431 R004.1511;33509 R004.1494;33575 R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-9093239) 67108864, degreeTerms% "06340 1;06342 -1;21819 -1;22221 -1;24228 -1;24350 -1;24772 -1;25903 -1;26627 -1;26880 -1;26089 -1;26305 -1;27001 -1;27098 -1;30504 -1;30576 -1;31002 -1;31086 -1;32152 -1;32201 -1;32633 -1;32699 -1;33110 -1;33152 -1;33218 -1;33296 -1;33330 -1;33368 -1;33431 -1;33509 -1;33575 -1;33653 -1;33731 -1;33822 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06342 R004.1464;21819 R004.1525;22221 R004.1473;24228 R004.1501;24350 R004.1474;24772 R004.1515;25903 R004.1475;26627 R004.1502;26880 R004.1476;26089 R004.1522;26305 R004.1477;27001 R004.1530;27098 R004.1478;30504 R004.1516;30576 R004.1479;31002 R004.1504;31086 R004.1480;32152 R004.1526;32201 R004.1489;32633 R004.1509;32699 R004.1490;33110 R004.1519;33152 R004.1491;33218 R004.1510;33296 R004.1492;33330 R004.1524;33368 R004.1493;33431 R004.1511;33509 R004.1494;33575 R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06340 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4349861) 67108864, degreeTerms% "06340 1;06341 -1;24676 -1;25178 -1;24888 -1;25364 -1;27470 -1;28347 -1;27815 -1;29005 -1;28458 -1;28568 -1;29117 -1;29249 -1;31392 -1;31464 -1;31754 -1;31838 -1;32152 -1;32201 -1;32633 -1;32699 -1;33110 -1;33152 -1;33218 -1;33296 -1;33330 -1;33368 -1;33431 -1;33509 -1;33575 -1;33653 -1;33731 -1;33822 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06341 R004.1464;24676 R004.1527;25178 R004.1481;24888 R004.1505;25364 R004.1533;27470 R004.1517;28347 R004.1483;27815 R004.1506;29005 R004.1534;28458 R004.1523;28568 R004.1485;29117 R004.1507;29249 R004.1486;31392 R004.1518;31464 R004.1487;31754 R004.1508;31838 R004.1488;32152 R004.1526;32201 R004.1489;32633 R004.1509;32699 R004.1490;33110 R004.1519;33152 R004.1491;33218 R004.1510;33296 R004.1492;33330 R004.1524;33368 R004.1493;33431 R004.1511;33509 R004.1494;33575 R004.1520;33653 R004.1495;33731 R004.1512;33822 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows07216
end
