module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P000
public import ENReplay.DegreeTransfer.R004
public import ENReplay.DegreeTransfer.R005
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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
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
public import ENReplay.Keys.P012
public import ENReplay.Keys.P017
public import ENReplay.Keys.P028
public import ENReplay.Keys.P056

@[expose] public section

/- ENReplay.Batches.Degree.B0114 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-7152435) 67108864, degreeTerms% "06382 1;06384 -1;21806 -1;22211 -1;24225 -1;24353 -1;24791 -1;25914 -1;26637 -1;26890 -1;26100 -1;26307 -1;27005 -1;27108 -1;30515 -1;30582 -1;31013 -1;31092 -1;32128 -1;32207 -1;32639 -1;32705 -1;33116 -1;33158 -1;33224 -1;33302 -1;33333 -1;33371 -1;33437 -1;33515 -1;33581 -1;33659 -1;33737 -1;33828 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06384 R004.1464;21806 R004.1537;22211 R004.1473;24225 R004.1536;24353 R004.1474;24791 R004.1515;25914 R004.1475;26637 R004.1502;26890 R004.1476;26100 R004.1522;26307 R004.1477;27005 R004.1530;27108 R004.1478;30515 R004.1516;30582 R004.1479;31013 R004.1504;31092 R004.1480;32128 R004.1535;32207 R004.1489;32639 R004.1509;32705 R004.1490;33116 R004.1519;33158 R004.1491;33224 R004.1510;33302 R004.1492;33333 R004.1524;33371 R004.1493;33437 R004.1511;33515 R004.1494;33581 R004.1520;33659 R004.1495;33737 R004.1512;33828 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06382 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2334919) 33554432, degreeTerms% "06382 1;06383 -1;24690 -1;25186 -1;24910 -1;25386 -1;27495 -1;28357 -1;27840 -1;29030 -1;28468 -1;28578 -1;29127 -1;29259 -1;31403 -1;31470 -1;31765 -1;31844 -1;32128 -1;32207 -1;32639 -1;32705 -1;33116 -1;33158 -1;33224 -1;33302 -1;33333 -1;33371 -1;33437 -1;33515 -1;33581 -1;33659 -1;33737 -1;33828 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06383 R004.1464;24690 R004.1527;25186 R004.1481;24910 R004.1505;25386 R004.1533;27495 R004.1517;28357 R004.1483;27840 R004.1506;29030 R004.1534;28468 R004.1523;28578 R004.1485;29127 R004.1507;29259 R004.1486;31403 R004.1518;31470 R004.1487;31765 R004.1508;31844 R004.1488;32128 R004.1535;32207 R004.1489;32639 R004.1509;32705 R004.1490;33116 R004.1519;33158 R004.1491;33224 R004.1510;33302 R004.1492;33333 R004.1524;33371 R004.1493;33437 R004.1511;33515 R004.1494;33581 R004.1520;33659 R004.1495;33737 R004.1512;33828 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2207469) 16777216, degreeTerms% "02681 1;02684 -1;06395 -1;07820 -1;09697 -1;10562 -1;10398 -1;11194 -1;13590 -1;13963 -1;12563 -1;12905 -1;12937 -1;13744 -1;14671 -1;14855 -1;14806 -1;15091 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02684 P000.0000;06395 P000.0032;07820 P000.0027;09697 P000.0036;10562 P000.0028;12563 P000.0005;12905 P000.0006;12937 R004.1542;13744 P000.0008;10398 P000.0040;11194 P000.0022;13590 P000.0023;13963 P000.0024;14671 R004.1545;14855 P000.0014;14806 P000.0015;15091 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-197663) 8388608, degreeTerms% "02681 1;02693 -1;05571 -1;07820 -1;07669 -1;10562 -1;09922 -1;11194 -1;13076 -1;13963 -1;09662 -1;12905 -1;10588 -1;13744 -1;13485 -1;14855 -1;13908 -1;15091 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02693 P000.0000;05571 P000.0025;07669 P000.0026;07820 P000.0027;10562 P000.0028;09662 P000.0002;10588 P000.0004;12905 P000.0006;13744 P000.0008;09922 P000.0018;13076 P000.0039;11194 P000.0022;13963 P000.0024;13485 P000.0010;13908 P000.0012;14855 P000.0014;15091 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-30239) 33554432, degreeTerms% "02681 1;02688 -1;05598 -1;09697 -1;07669 -1;10562 -1;09843 -1;13590 -1;13076 -1;13963 -1;07763 -1;12937 -1;10588 -1;13744 -1;11096 -1;14806 -1;13908 -1;15091 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02688 P000.0000;05598 P000.0029;07669 P000.0026;09697 P000.0036;10562 P000.0028;07763 R004.1543;10588 P000.0004;12937 R004.1542;13744 P000.0008;09843 P000.0019;13076 P000.0039;13590 P000.0023;13963 P000.0024;11096 P000.0011;13908 P000.0012;14806 P000.0015;15091 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1681481) 67108864, degreeTerms% "02681 1;02682 -1;08262 -1;10398 -1;09922 -1;11194 -1;09843 -1;13590 -1;13076 -1;13963 -1;10289 -1;14671 -1;13485 -1;14855 -1;11096 -1;14806 -1;13908 -1;15091 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02682 P000.0000;08262 P000.0042;09922 P000.0018;09843 P000.0019;13076 P000.0039;10398 P000.0040;11194 P000.0022;13590 P000.0023;13963 P000.0024;10289 P000.0009;13485 P000.0010;11096 P000.0011;13908 P000.0012;14671 R004.1545;14855 P000.0014;14806 P000.0015;15091 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02681 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1085515) 67108864, degreeTerms% "02681 1;02683 -1;06237 -1;12563 -1;09662 -1;12905 -1;07763 -1;12937 -1;10588 -1;13744 -1;10289 -1;14671 -1;13485 -1;14855 -1;11096 -1;14806 -1;13908 -1;15091 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02683 P000.0000;06237 P000.0001;09662 P000.0002;07763 R004.1543;10588 P000.0004;12563 P000.0005;12905 P000.0006;12937 R004.1542;13744 P000.0008;10289 P000.0009;13485 P000.0010;11096 P000.0011;13908 P000.0012;14671 R004.1545;14855 P000.0014;14806 P000.0015;15091 P000.0016"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3559733) 67108864, degreeTerms% "06389 1;06395 -1;16577 -1;17350 -1;18671 -1;19656 -1;18733 -1;19757 -1;23001 -1;23365 -1;22215 -1;24356 -1;25911 -1;26893 -1;26310 -1;27111 -1;30583 -1;31093 -1;25188 -1;25388 -1;28360 -1;29033 -1;28581 -1;29262 -1;31471 -1;31845 -1;32208 -1;32706 -1;33159 -1;33303 -1;33372 -1;33516 -1;33660 -1;33829 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06395 R004.1464;16577 R004.1465;17350 R004.1466;18671 R004.1467;19656 R004.1468;18733 R004.1528;19757 R004.1470;23001 R004.1471;23365 R004.1472;22215 R004.1473;24356 R004.1474;25911 R004.1475;26893 R004.1476;26310 R004.1477;27111 R004.1478;30583 R004.1479;31093 R004.1480;25188 R004.1481;25388 R004.1533;28360 R004.1483;29033 R004.1534;28581 R004.1485;29262 R004.1486;31471 R004.1487;31845 R004.1488;32208 R004.1489;32706 R004.1490;33159 R004.1491;33303 R004.1492;33372 R004.1493;33516 R004.1494;33660 R004.1495;33829 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-47331) 524288, degreeTerms% "06389 1;06394 -1;16953 -1;17350 -1;19463 -1;19656 -1;19545 -1;19757 -1;23274 -1;23365 -1;24230 -1;24356 -1;26640 -1;26893 -1;27008 -1;27111 -1;31015 -1;31093 -1;24914 -1;25388 -1;27845 -1;29033 -1;29130 -1;29262 -1;31767 -1;31845 -1;32640 -1;32706 -1;33225 -1;33303 -1;33438 -1;33516 -1;33738 -1;33829 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06394 R004.1464;16953 R004.1497;17350 R004.1466;19463 R004.1498;19656 R004.1468;19545 R004.1499;19757 R004.1470;23274 R004.1500;23365 R004.1472;24230 R004.1536;24356 R004.1474;26640 R004.1502;26893 R004.1476;27008 R004.1530;27111 R004.1478;31015 R004.1504;31093 R004.1480;24914 R004.1505;25388 R004.1533;27845 R004.1506;29033 R004.1534;29130 R004.1507;29262 R004.1486;31767 R004.1508;31845 R004.1488;32640 R004.1509;32706 R004.1490;33225 R004.1510;33303 R004.1492;33438 R004.1511;33516 R004.1494;33738 R004.1512;33829 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6396087) 67108864, degreeTerms% "06389 1;06393 -1;18038 -1;18671 -1;19463 -1;19656 -1;22745 -1;23001 -1;23274 -1;23365 -1;24776 -1;25911 -1;26640 -1;26893 -1;30517 -1;30583 -1;31015 -1;31093 -1;27490 -1;28360 -1;27845 -1;29033 -1;31405 -1;31471 -1;31767 -1;31845 -1;33117 -1;33159 -1;33225 -1;33303 -1;33582 -1;33660 -1;33738 -1;33829 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06393 R004.1464;18038 R004.1513;18671 R004.1467;19463 R004.1498;19656 R004.1468;22745 R004.1514;23001 R004.1471;23274 R004.1500;23365 R004.1472;24776 R004.1515;25911 R004.1475;26640 R004.1502;26893 R004.1476;30517 R004.1516;30583 R004.1479;31015 R004.1504;31093 R004.1480;27490 R004.1517;28360 R004.1483;27845 R004.1506;29033 R004.1534;31405 R004.1518;31471 R004.1487;31767 R004.1508;31845 R004.1488;33117 R004.1519;33159 R004.1491;33225 R004.1510;33303 R004.1492;33582 R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1000127) 67108864, degreeTerms% "06389 1;06392 -1;18460 -1;18733 -1;19545 -1;19757 -1;22745 -1;23001 -1;23274 -1;23365 -1;26097 -1;26310 -1;27008 -1;27111 -1;30517 -1;30583 -1;31015 -1;31093 -1;28471 -1;28581 -1;29130 -1;29262 -1;31405 -1;31471 -1;31767 -1;31845 -1;33334 -1;33372 -1;33438 -1;33516 -1;33582 -1;33660 -1;33738 -1;33829 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06392 R004.1464;18460 R004.1521;18733 R004.1528;19545 R004.1499;19757 R004.1470;22745 R004.1514;23001 R004.1471;23274 R004.1500;23365 R004.1472;26097 R004.1522;26310 R004.1477;27008 R004.1530;27111 R004.1478;30517 R004.1516;30583 R004.1479;31015 R004.1504;31093 R004.1480;28471 R004.1523;28581 R004.1485;29130 R004.1507;29262 R004.1486;31405 R004.1518;31471 R004.1487;31767 R004.1508;31845 R004.1488;33334 R004.1524;33372 R004.1493;33438 R004.1511;33516 R004.1494;33582 R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2269337) 67108864, degreeTerms% "06389 1;06391 -1;21811 -1;22215 -1;24230 -1;24356 -1;24776 -1;25911 -1;26640 -1;26893 -1;26097 -1;26310 -1;27008 -1;27111 -1;30517 -1;30583 -1;31015 -1;31093 -1;32134 -1;32208 -1;32640 -1;32706 -1;33117 -1;33159 -1;33225 -1;33303 -1;33334 -1;33372 -1;33438 -1;33516 -1;33582 -1;33660 -1;33738 -1;33829 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06391 R004.1464;21811 R004.1537;22215 R004.1473;24230 R004.1536;24356 R004.1474;24776 R004.1515;25911 R004.1475;26640 R004.1502;26893 R004.1476;26097 R004.1522;26310 R004.1477;27008 R004.1530;27111 R004.1478;30517 R004.1516;30583 R004.1479;31015 R004.1504;31093 R004.1480;32134 R004.1535;32208 R004.1489;32640 R004.1509;32706 R004.1490;33117 R004.1519;33159 R004.1491;33225 R004.1510;33303 R004.1492;33334 R004.1524;33372 R004.1493;33438 R004.1511;33516 R004.1494;33582 R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06389 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-10919103) 33554432, degreeTerms% "06389 1;06390 -1;24695 -1;25188 -1;24914 -1;25388 -1;27490 -1;28360 -1;27845 -1;29033 -1;28471 -1;28581 -1;29130 -1;29262 -1;31405 -1;31471 -1;31767 -1;31845 -1;32134 -1;32208 -1;32640 -1;32706 -1;33117 -1;33159 -1;33225 -1;33303 -1;33334 -1;33372 -1;33438 -1;33516 -1;33582 -1;33660 -1;33738 -1;33829 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06390 R004.1464;24695 R004.1527;25188 R004.1481;24914 R004.1505;25388 R004.1533;27490 R004.1517;28360 R004.1483;27845 R004.1506;29033 R004.1534;28471 R004.1523;28581 R004.1485;29130 R004.1507;29262 R004.1486;31405 R004.1518;31471 R004.1487;31767 R004.1508;31845 R004.1488;32134 R004.1535;32208 R004.1489;32640 R004.1509;32706 R004.1490;33117 R004.1519;33159 R004.1491;33225 R004.1510;33303 R004.1492;33334 R004.1524;33372 R004.1493;33438 R004.1511;33516 R004.1494;33582 R004.1520;33660 R004.1495;33738 R004.1512;33829 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-261743) 8388608, degreeTerms% "02720 1;02722 -1;06402 -1;07865 -1;09671 -1;10688 -1;10379 -1;11248 -1;13605 -1;14043 -1;12569 -1;12988 -1;12931 -1;13771 -1;14650 -1;14872 -1;14781 -1;15104 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02722 P000.0000;06402 P000.0001;09671 P000.0002;07865 P000.0003;10688 P000.0004;12569 P000.0005;12931 R004.1538;12988 P000.0007;13771 P000.0008;10379 P000.0034;13605 P000.0010;11248 P000.0011;14043 P000.0012;14650 P000.0033;14781 P000.0014;14872 P000.0031;15104 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-193593) 33554432, degreeTerms% "02720 1;02729 -1;05669 -1;07865 -1;07681 -1;10688 -1;09985 -1;11248 -1;13056 -1;14043 -1;09735 -1;12988 -1;10581 -1;13771 -1;13520 -1;14872 -1;13896 -1;15104 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02729 P000.0000;05669 P000.0029;07681 P000.0026;09735 P000.0030;10581 P000.0028;07865 P000.0003;10688 P000.0004;12988 P000.0007;13771 P000.0008;09985 P000.0019;13056 P000.0020;13520 P000.0023;13896 P000.0024;11248 P000.0011;14043 P000.0012;14872 P000.0031;15104 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-349891) 16777216, degreeTerms% "02720 1;02734 -1;05584 -1;09671 -1;07681 -1;10688 -1;09801 -1;13605 -1;13056 -1;14043 -1;07750 -1;12931 -1;10581 -1;13771 -1;11077 -1;14781 -1;13896 -1;15104 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02734 P000.0000;05584 P000.0025;07681 P000.0026;07750 R004.1539;10581 P000.0028;09671 P000.0002;10688 P000.0004;12931 R004.1538;13771 P000.0008;09801 P000.0018;13056 P000.0020;11077 P000.0022;13896 P000.0024;13605 P000.0010;14043 P000.0012;14781 P000.0014;15104 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-516815) 67108864, degreeTerms% "02720 1;02721 -1;08229 -1;10379 -1;09985 -1;11248 -1;09801 -1;13605 -1;13056 -1;14043 -1;10355 -1;14650 -1;13520 -1;14872 -1;11077 -1;14781 -1;13896 -1;15104 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02721 P000.0000;08229 P000.0017;09801 P000.0018;09985 P000.0019;13056 P000.0020;10355 P000.0021;11077 P000.0022;13520 P000.0023;13896 P000.0024;10379 P000.0034;13605 P000.0010;11248 P000.0011;14043 P000.0012;14650 P000.0033;14781 P000.0014;14872 P000.0031;15104 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02720 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2642385) 67108864, degreeTerms% "02720 1;02725 -1;06363 -1;12569 -1;09735 -1;12988 -1;07750 -1;12931 -1;10581 -1;13771 -1;10355 -1;14650 -1;13520 -1;14872 -1;11077 -1;14781 -1;13896 -1;15104 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02725 P000.0000;06363 P000.0032;07750 R004.1539;09735 P000.0030;10581 P000.0028;12569 P000.0005;12931 R004.1538;12988 P000.0007;13771 P000.0008;10355 P000.0021;11077 P000.0022;13520 P000.0023;13896 P000.0024;14650 P000.0033;14781 P000.0014;14872 P000.0031;15104 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-153955) 8388608, degreeTerms% "06396 1;06402 -1;16578 -1;17351 -1;18668 -1;19659 -1;18730 -1;19758 -1;23004 -1;23368 -1;22225 -1;24361 -1;25910 -1;26902 -1;26312 -1;27117 -1;30584 -1;31094 -1;25191 -1;25390 -1;28366 -1;29037 -1;28587 -1;29268 -1;31472 -1;31846 -1;32209 -1;32707 -1;33160 -1;33304 -1;33373 -1;33517 -1;33661 -1;33830 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06402 R004.1464;16578 R004.1465;17351 R004.1466;18668 R004.1467;19659 R004.1468;18730 R004.1528;19758 R004.1470;23004 R004.1471;23368 R004.1472;22225 R004.1473;24361 R004.1474;25910 R004.1475;26902 R004.1476;26312 R004.1529;27117 R004.1478;30584 R004.1479;31094 R004.1480;25191 R004.1481;25390 R004.1533;28366 R004.1483;29037 R004.1534;28587 R004.1485;29268 R004.1486;31472 R004.1487;31846 R004.1488;32209 R004.1489;32707 R004.1490;33160 R004.1491;33304 R004.1492;33373 R004.1493;33517 R004.1494;33661 R004.1495;33830 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1016661) 67108864, degreeTerms% "06396 1;06401 -1;16968 -1;17351 -1;19464 -1;19659 -1;19547 -1;19758 -1;23276 -1;23368 -1;24235 -1;24361 -1;26649 -1;26902 -1;27012 -1;27117 -1;31016 -1;31094 -1;24928 -1;25390 -1;27865 -1;29037 -1;29136 -1;29268 -1;31768 -1;31846 -1;32641 -1;32707 -1;33226 -1;33304 -1;33439 -1;33517 -1;33739 -1;33830 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06401 R004.1464;16968 R004.1497;17351 R004.1466;19464 R004.1498;19659 R004.1468;19547 R004.1499;19758 R004.1470;23276 R004.1500;23368 R004.1472;24235 R004.1501;24361 R004.1474;26649 R004.1502;26902 R004.1476;27012 R004.1530;27117 R004.1478;31016 R004.1504;31094 R004.1480;24928 R004.1505;25390 R004.1533;27865 R004.1506;29037 R004.1534;29136 R004.1507;29268 R004.1486;31768 R004.1508;31846 R004.1488;32641 R004.1509;32707 R004.1490;33226 R004.1510;33304 R004.1492;33439 R004.1511;33517 R004.1494;33739 R004.1512;33830 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (726693) 67108864, degreeTerms% "06396 1;06400 -1;18034 -1;18668 -1;19464 -1;19659 -1;22748 -1;23004 -1;23276 -1;23368 -1;24773 -1;25910 -1;26649 -1;26902 -1;30518 -1;30584 -1;31016 -1;31094 -1;27489 -1;28366 -1;27865 -1;29037 -1;31406 -1;31472 -1;31768 -1;31846 -1;33118 -1;33160 -1;33226 -1;33304 -1;33583 -1;33661 -1;33739 -1;33830 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06400 R004.1464;18034 R004.1513;18668 R004.1467;19464 R004.1498;19659 R004.1468;22748 R004.1514;23004 R004.1471;23276 R004.1500;23368 R004.1472;24773 R004.1515;25910 R004.1475;26649 R004.1502;26902 R004.1476;30518 R004.1516;30584 R004.1479;31016 R004.1504;31094 R004.1480;27489 R004.1517;28366 R004.1483;27865 R004.1506;29037 R004.1534;31406 R004.1518;31472 R004.1487;31768 R004.1508;31846 R004.1488;33118 R004.1519;33160 R004.1491;33226 R004.1510;33304 R004.1492;33583 R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-456227) 33554432, degreeTerms% "06396 1;06399 -1;18457 -1;18730 -1;19547 -1;19758 -1;22748 -1;23004 -1;23276 -1;23368 -1;26096 -1;26312 -1;27012 -1;27117 -1;30518 -1;30584 -1;31016 -1;31094 -1;28477 -1;28587 -1;29136 -1;29268 -1;31406 -1;31472 -1;31768 -1;31846 -1;33335 -1;33373 -1;33439 -1;33517 -1;33583 -1;33661 -1;33739 -1;33830 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06399 R004.1464;18457 R004.1521;18730 R004.1528;19547 R004.1499;19758 R004.1470;22748 R004.1514;23004 R004.1471;23276 R004.1500;23368 R004.1472;26096 R004.1522;26312 R004.1529;27012 R004.1530;27117 R004.1478;30518 R004.1516;30584 R004.1479;31016 R004.1504;31094 R004.1480;28477 R004.1523;28587 R004.1485;29136 R004.1507;29268 R004.1486;31406 R004.1518;31472 R004.1487;31768 R004.1508;31846 R004.1488;33335 R004.1524;33373 R004.1493;33439 R004.1511;33517 R004.1494;33583 R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2903397) 67108864, degreeTerms% "06396 1;06398 -1;21820 -1;22225 -1;24235 -1;24361 -1;24773 -1;25910 -1;26649 -1;26902 -1;26096 -1;26312 -1;27012 -1;27117 -1;30518 -1;30584 -1;31016 -1;31094 -1;32153 -1;32209 -1;32641 -1;32707 -1;33118 -1;33160 -1;33226 -1;33304 -1;33335 -1;33373 -1;33439 -1;33517 -1;33583 -1;33661 -1;33739 -1;33830 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06398 R004.1464;21820 R004.1537;22225 R004.1473;24235 R004.1501;24361 R004.1474;24773 R004.1515;25910 R004.1475;26649 R004.1502;26902 R004.1476;26096 R004.1522;26312 R004.1529;27012 R004.1530;27117 R004.1478;30518 R004.1516;30584 R004.1479;31016 R004.1504;31094 R004.1480;32153 R004.1535;32209 R004.1489;32641 R004.1509;32707 R004.1490;33118 R004.1519;33160 R004.1491;33226 R004.1510;33304 R004.1492;33335 R004.1524;33373 R004.1493;33439 R004.1511;33517 R004.1494;33583 R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06396 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (193245) 16777216, degreeTerms% "06396 1;06397 -1;24710 -1;25191 -1;24928 -1;25390 -1;27489 -1;28366 -1;27865 -1;29037 -1;28477 -1;28587 -1;29136 -1;29268 -1;31406 -1;31472 -1;31768 -1;31846 -1;32153 -1;32209 -1;32641 -1;32707 -1;33118 -1;33160 -1;33226 -1;33304 -1;33335 -1;33373 -1;33439 -1;33517 -1;33583 -1;33661 -1;33739 -1;33830 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06397 R004.1464;24710 R004.1527;25191 R004.1481;24928 R004.1505;25390 R004.1533;27489 R004.1517;28366 R004.1483;27865 R004.1506;29037 R004.1534;28477 R004.1523;28587 R004.1485;29136 R004.1507;29268 R004.1486;31406 R004.1518;31472 R004.1487;31768 R004.1508;31846 R004.1488;32153 R004.1535;32209 R004.1489;32641 R004.1509;32707 R004.1490;33118 R004.1519;33160 R004.1491;33226 R004.1510;33304 R004.1492;33335 R004.1524;33373 R004.1493;33439 R004.1511;33517 R004.1494;33583 R004.1520;33661 R004.1495;33739 R004.1512;33830 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-305637) 67108864, degreeTerms% "02795 1;02799 -1;06409 -1;07871 -1;10220 -1;10731 -1;10417 -1;11260 -1;13627 -1;14055 -1;12649 -1;13192 -1;13665 -1;14106 -1;14687 -1;14885 -1;15130 -1;15292 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02799 P000.0048;06409 P000.0065;07871 P000.0050;10220 P000.0066;10731 P000.0052;10417 P000.0067;11260 P000.0054;13627 P000.0068;14055 P000.0056;12649 P000.0069;13192 P000.0058;13665 P000.0070;14106 P000.0060;14687 P000.0071;14885 P000.0062;15130 P000.0072;15292 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-115389) 16777216, degreeTerms% "02795 1;02804 -1;05691 -1;07871 -1;07914 -1;10731 -1;10056 -1;11260 -1;13143 -1;14055 -1;10114 -1;13192 -1;11343 -1;14106 -1;14603 -1;14885 -1;14958 -1;15292 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02804 P000.0048;05691 P000.0049;07871 P000.0050;07914 P000.0051;10731 P000.0052;10056 P000.0053;11260 P000.0054;13143 P000.0055;14055 P000.0056;10114 P000.0057;13192 P000.0058;11343 P000.0059;14106 P000.0060;14603 P000.0061;14885 P000.0062;14958 P000.0063;15292 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-269489) 67108864, degreeTerms% "02795 1;02798 -1;06589 -1;10220 -1;07914 -1;10731 -1;12591 -1;13627 -1;13143 -1;14055 -1;10659 -1;13665 -1;11343 -1;14106 -1;14782 -1;15130 -1;14958 -1;15292 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02798 P000.0048;06589 P000.0073;07914 P000.0051;10220 P000.0066;10731 P000.0052;12591 P000.0074;13143 P000.0055;13627 P000.0068;14055 P000.0056;10659 P000.0075;11343 P000.0059;13665 P000.0070;14106 P000.0060;14782 P000.0076;14958 P000.0063;15130 P000.0072;15292 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-534621) 67108864, degreeTerms% "02795 1;02797 -1;08807 -1;10417 -1;10056 -1;11260 -1;12591 -1;13627 -1;13143 -1;14055 -1;13602 -1;14687 -1;14603 -1;14885 -1;14782 -1;15130 -1;14958 -1;15292 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02797 P000.0048;08807 P000.0077;10056 P000.0053;10417 P000.0067;11260 P000.0054;12591 P000.0074;13143 P000.0055;13627 P000.0068;14055 P000.0056;13602 P000.0078;14603 P000.0061;14687 P000.0071;14885 P000.0062;14782 P000.0076;14958 P000.0063;15130 P000.0072;15292 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02795 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-254103) 67108864, degreeTerms% "02795 1;02796 -1;08841 -1;12649 -1;10114 -1;13192 -1;10659 -1;13665 -1;11343 -1;14106 -1;13602 -1;14687 -1;14603 -1;14885 -1;14782 -1;15130 -1;14958 -1;15292 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02796 P000.0048;08841 P000.0079;10114 P000.0057;12649 P000.0069;13192 P000.0058;10659 P000.0075;11343 P000.0059;13665 P000.0070;14106 P000.0060;13602 P000.0078;14603 P000.0061;14687 P000.0071;14885 P000.0062;14782 P000.0076;14958 P000.0063;15130 P000.0072;15292 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (135779) 67108864, degreeTerms% "06403 1;06409 -1;16579 -1;17352 -1;18678 -1;19660 -1;18736 -1;19760 -1;23010 -1;23370 -1;22281 -1;24364 -1;25920 -1;26905 -1;26316 -1;27118 -1;30585 -1;31095 -1;25192 -1;25392 -1;28367 -1;29039 -1;28588 -1;29269 -1;31473 -1;31847 -1;32276 -1;32786 -1;33239 -1;33886 -1;33452 -1;33983 -1;34159 -1;34355 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06409 R004.1546;16579 R004.1547;17352 R004.1548;18678 R004.1549;19660 R004.1550;18736 R004.1551;19760 R004.1552;23010 R004.1553;23370 R004.1554;22281 R004.1555;24364 R004.1556;25920 R004.1557;26905 R004.1558;26316 R004.1559;27118 R004.1560;30585 R004.1561;31095 R004.1562;25192 R004.1563;25392 R004.1564;28367 R004.1565;29039 R004.1566;28588 R004.1567;29269 R004.1568;31473 R004.1569;31847 R004.1570;32276 R004.1571;32786 R004.1572;33239 R004.1573;33886 R004.1574;33452 R004.1575;33983 R004.1576;34159 R004.1577;34355 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (45849) 67108864, degreeTerms% "06403 1;06408 -1;16969 -1;17352 -1;19466 -1;19660 -1;19550 -1;19760 -1;23280 -1;23370 -1;24237 -1;24364 -1;26652 -1;26905 -1;27014 -1;27118 -1;31017 -1;31095 -1;24931 -1;25392 -1;27868 -1;29039 -1;29137 -1;29269 -1;31769 -1;31847 -1;32708 -1;32786 -1;33831 -1;33886 -1;33932 -1;33983 -1;34250 -1;34355 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06408 R004.1546;16969 R004.1579;17352 R004.1548;19466 R004.1580;19660 R004.1550;19550 R004.1581;19760 R004.1552;23280 R004.1582;23370 R004.1554;24237 R004.1583;24364 R004.1556;26652 R004.1584;26905 R004.1558;27014 R004.1585;27118 R004.1560;31017 R004.1586;31095 R004.1562;24931 R004.1587;25392 R004.1564;27868 R004.1588;29039 R004.1566;29137 R004.1589;29269 R004.1568;31769 R004.1590;31847 R004.1570;32708 R004.1591;32786 R004.1572;33831 R004.1592;33886 R004.1574;33932 R004.1593;33983 R004.1576;34250 R004.1594;34355 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-32539) 8388608, degreeTerms% "06403 1;06407 -1;18411 -1;18678 -1;19466 -1;19660 -1;22754 -1;23010 -1;23280 -1;23370 -1;25793 -1;25920 -1;26652 -1;26905 -1;30519 -1;30585 -1;31017 -1;31095 -1;27726 -1;28367 -1;27868 -1;29039 -1;31407 -1;31473 -1;31769 -1;31847 -1;33161 -1;33239 -1;33831 -1;33886 -1;34068 -1;34159 -1;34250 -1;34355 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06407 R004.1546;18411 R004.1595;18678 R004.1549;19466 R004.1580;19660 R004.1550;22754 R004.1596;23010 R004.1553;23280 R004.1582;23370 R004.1554;25793 R004.1597;25920 R004.1557;26652 R004.1584;26905 R004.1558;30519 R004.1598;30585 R004.1561;31017 R004.1586;31095 R004.1562;27726 R004.1599;28367 R004.1565;27868 R004.1588;29039 R004.1566;31407 R005.1600;31473 R004.1569;31769 R004.1590;31847 R004.1570;33161 R005.1601;33239 R004.1573;33831 R004.1592;33886 R004.1574;34068 R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-267413) 33554432, degreeTerms% "06403 1;06406 -1;18512 -1;18736 -1;19550 -1;19760 -1;22754 -1;23010 -1;23280 -1;23370 -1;26161 -1;26316 -1;27014 -1;27118 -1;30519 -1;30585 -1;31017 -1;31095 -1;28478 -1;28588 -1;29137 -1;29269 -1;31407 -1;31473 -1;31769 -1;31847 -1;33374 -1;33452 -1;33932 -1;33983 -1;34068 -1;34159 -1;34250 -1;34355 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06406 R004.1546;18512 R005.1603;18736 R004.1551;19550 R004.1581;19760 R004.1552;22754 R004.1596;23010 R004.1553;23280 R004.1582;23370 R004.1554;26161 R005.1604;26316 R004.1559;27014 R004.1585;27118 R004.1560;30519 R004.1598;30585 R004.1561;31017 R004.1586;31095 R004.1562;28478 R005.1605;28588 R004.1567;29137 R004.1589;29269 R004.1568;31407 R005.1600;31473 R004.1569;31769 R004.1590;31847 R004.1570;33374 R005.1606;33452 R004.1575;33932 R004.1593;33983 R004.1576;34068 R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-163499) 67108864, degreeTerms% "06403 1;06405 -1;21867 -1;22281 -1;24237 -1;24364 -1;25793 -1;25920 -1;26652 -1;26905 -1;26161 -1;26316 -1;27014 -1;27118 -1;30519 -1;30585 -1;31017 -1;31095 -1;32210 -1;32276 -1;32708 -1;32786 -1;33161 -1;33239 -1;33831 -1;33886 -1;33374 -1;33452 -1;33932 -1;33983 -1;34068 -1;34159 -1;34250 -1;34355 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06405 R004.1546;21867 R005.1607;22281 R004.1555;24237 R004.1583;24364 R004.1556;25793 R004.1597;25920 R004.1557;26652 R004.1584;26905 R004.1558;26161 R005.1604;26316 R004.1559;27014 R004.1585;27118 R004.1560;30519 R004.1598;30585 R004.1561;31017 R004.1586;31095 R004.1562;32210 R005.1608;32276 R004.1571;32708 R004.1591;32786 R004.1572;33161 R005.1601;33239 R004.1573;33831 R004.1592;33886 R004.1574;33374 R005.1606;33452 R004.1575;33932 R004.1593;33983 R004.1576;34068 R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06403 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-824725) 67108864, degreeTerms% "06403 1;06404 -1;24711 -1;25192 -1;24931 -1;25392 -1;27726 -1;28367 -1;27868 -1;29039 -1;28478 -1;28588 -1;29137 -1;29269 -1;31407 -1;31473 -1;31769 -1;31847 -1;32210 -1;32276 -1;32708 -1;32786 -1;33161 -1;33239 -1;33831 -1;33886 -1;33374 -1;33452 -1;33932 -1;33983 -1;34068 -1;34159 -1;34250 -1;34355 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06404 R004.1546;24711 R005.1609;25192 R004.1563;24931 R004.1587;25392 R004.1564;27726 R004.1599;28367 R004.1565;27868 R004.1588;29039 R004.1566;28478 R005.1605;28588 R004.1567;29137 R004.1589;29269 R004.1568;31407 R005.1600;31473 R004.1569;31769 R004.1590;31847 R004.1570;32210 R005.1608;32276 R004.1571;32708 R004.1591;32786 R004.1572;33161 R005.1601;33239 R004.1573;33831 R004.1592;33886 R004.1574;33374 R005.1606;33452 R004.1575;33932 R004.1593;33983 R004.1576;34068 R005.1602;34159 R004.1577;34250 R004.1594;34355 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-452905) 16777216, degreeTerms% "02871 1;02875 -1;06416 -1;07896 -1;10225 -1;10764 -1;10424 -1;11286 -1;13634 -1;14081 -1;12656 -1;13211 -1;13685 -1;14133 -1;14708 -1;14925 -1;15180 -1;15342 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02875 P000.0048;06416 P000.0065;07896 P000.0050;10225 P000.0087;10764 P000.0052;10424 P000.0067;11286 P000.0054;13634 P000.0088;14081 P000.0056;12656 P000.0089;13211 P000.0058;13685 P000.0070;14133 P000.0060;14708 P000.0090;14925 P000.0062;15180 P000.0072;15342 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-67727) 67108864, degreeTerms% "02871 1;02880 -1;05724 -1;07896 -1;07933 -1;10764 -1;10089 -1;11286 -1;13168 -1;14081 -1;10127 -1;13211 -1;11363 -1;14133 -1;14620 -1;14925 -1;14998 -1;15342 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02880 P000.0048;05724 P000.0049;07896 P000.0050;07933 P000.0051;10764 P000.0052;10089 P000.0053;11286 P000.0054;13168 P000.0055;14081 P000.0056;10127 P000.0057;13211 P000.0058;11363 P000.0059;14133 P000.0060;14620 P000.0081;14925 P000.0062;14998 P000.0063;15342 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-874535) 67108864, degreeTerms% "02871 1;02874 -1;06484 -1;10225 -1;07933 -1;10764 -1;12619 -1;13634 -1;13168 -1;14081 -1;10505 -1;13685 -1;11363 -1;14133 -1;14796 -1;15180 -1;14998 -1;15342 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02874 P000.0048;06484 P000.0073;07933 P000.0051;10225 P000.0087;10764 P000.0052;12619 P000.0074;13168 P000.0055;13634 P000.0088;14081 P000.0056;10505 P000.0075;11363 P000.0059;13685 P000.0070;14133 P000.0060;14796 P000.0076;14998 P000.0063;15180 P000.0072;15342 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-488415) 67108864, degreeTerms% "02871 1;02873 -1;08828 -1;10424 -1;10089 -1;11286 -1;12619 -1;13634 -1;13168 -1;14081 -1;13614 -1;14708 -1;14620 -1;14925 -1;14796 -1;15180 -1;14998 -1;15342 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02873 P000.0048;08828 P000.0077;10089 P000.0053;10424 P000.0067;11286 P000.0054;12619 P000.0074;13168 P000.0055;13634 P000.0088;14081 P000.0056;13614 P000.0078;14620 P000.0081;14708 P000.0090;14925 P000.0062;14796 P000.0076;14998 P000.0063;15180 P000.0072;15342 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02871 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-44053) 8388608, degreeTerms% "02871 1;02872 -1;08855 -1;12656 -1;10127 -1;13211 -1;10505 -1;13685 -1;11363 -1;14133 -1;13614 -1;14708 -1;14620 -1;14925 -1;14796 -1;15180 -1;14998 -1;15342 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02872 P000.0048;08855 P000.0079;10127 P000.0057;12656 P000.0089;13211 P000.0058;10505 P000.0075;11363 P000.0059;13685 P000.0070;14133 P000.0060;13614 P000.0078;14620 P000.0081;14708 P000.0090;14925 P000.0062;14796 P000.0076;14998 P000.0063;15180 P000.0072;15342 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-610935) 16777216, degreeTerms% "06410 1;06416 -1;16580 -1;17353 -1;18679 -1;19661 -1;18737 -1;19761 -1;23011 -1;23371 -1;22282 -1;24365 -1;25921 -1;26906 -1;26319 -1;27120 -1;30587 -1;31097 -1;25194 -1;25394 -1;28369 -1;29041 -1;28590 -1;29271 -1;31475 -1;31849 -1;32277 -1;32787 -1;33240 -1;33887 -1;33453 -1;33984 -1;34160 -1;34356 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06416 R004.1546;16580 R004.1547;17353 R004.1548;18679 R004.1549;19661 R004.1550;18737 R004.1551;19761 R004.1552;23011 R004.1553;23371 R004.1554;22282 R004.1555;24365 R004.1556;25921 R004.1557;26906 R004.1558;26319 R004.1559;27120 R004.1560;30587 R004.1561;31097 R004.1562;25194 R004.1563;25394 R004.1564;28369 R004.1565;29041 R004.1566;28590 R004.1567;29271 R004.1568;31475 R004.1569;31849 R004.1570;32277 R004.1571;32787 R004.1572;33240 R004.1573;33887 R004.1574;33453 R004.1575;33984 R004.1576;34160 R004.1577;34356 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1069153) 67108864, degreeTerms% "06410 1;06415 -1;16974 -1;17353 -1;19467 -1;19661 -1;19551 -1;19761 -1;23281 -1;23371 -1;24238 -1;24365 -1;26653 -1;26906 -1;27015 -1;27120 -1;31018 -1;31097 -1;24936 -1;25394 -1;27873 -1;29041 -1;29138 -1;29271 -1;31770 -1;31849 -1;32709 -1;32787 -1;33832 -1;33887 -1;33933 -1;33984 -1;34251 -1;34356 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06415 R004.1546;16974 R004.1579;17353 R004.1548;19467 R004.1580;19661 R004.1550;19551 R004.1581;19761 R004.1552;23281 R004.1582;23371 R004.1554;24238 R004.1583;24365 R004.1556;26653 R004.1584;26906 R004.1558;27015 R005.1610;27120 R004.1560;31018 R004.1586;31097 R004.1562;24936 R004.1587;25394 R004.1564;27873 R004.1588;29041 R004.1566;29138 R004.1589;29271 R004.1568;31770 R004.1590;31849 R004.1570;32709 R004.1591;32787 R004.1572;33832 R004.1592;33887 R004.1574;33933 R004.1593;33984 R004.1576;34251 R004.1594;34356 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1834005) 67108864, degreeTerms% "06410 1;06414 -1;18407 -1;18679 -1;19467 -1;19661 -1;22755 -1;23011 -1;23281 -1;23371 -1;25784 -1;25921 -1;26653 -1;26906 -1;30520 -1;30587 -1;31018 -1;31097 -1;27730 -1;28369 -1;27873 -1;29041 -1;31408 -1;31475 -1;31770 -1;31849 -1;33162 -1;33240 -1;33832 -1;33887 -1;34069 -1;34160 -1;34251 -1;34356 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06414 R004.1546;18407 R004.1595;18679 R004.1549;19467 R004.1580;19661 R004.1550;22755 R004.1596;23011 R004.1553;23281 R004.1582;23371 R004.1554;25784 R004.1597;25921 R004.1557;26653 R004.1584;26906 R004.1558;30520 R004.1598;30587 R004.1561;31018 R004.1586;31097 R004.1562;27730 R004.1599;28369 R004.1565;27873 R004.1588;29041 R004.1566;31408 R005.1600;31475 R004.1569;31770 R004.1590;31849 R004.1570;33162 R005.1601;33240 R004.1573;33832 R004.1592;33887 R004.1574;34069 R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-251041) 16777216, degreeTerms% "06410 1;06413 -1;18513 -1;18737 -1;19551 -1;19761 -1;22755 -1;23011 -1;23281 -1;23371 -1;26163 -1;26319 -1;27015 -1;27120 -1;30520 -1;30587 -1;31018 -1;31097 -1;28479 -1;28590 -1;29138 -1;29271 -1;31408 -1;31475 -1;31770 -1;31849 -1;33375 -1;33453 -1;33933 -1;33984 -1;34069 -1;34160 -1;34251 -1;34356 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06413 R004.1546;18513 R005.1603;18737 R004.1551;19551 R004.1581;19761 R004.1552;22755 R004.1596;23011 R004.1553;23281 R004.1582;23371 R004.1554;26163 R005.1604;26319 R004.1559;27015 R005.1610;27120 R004.1560;30520 R004.1598;30587 R004.1561;31018 R004.1586;31097 R004.1562;28479 R005.1605;28590 R004.1567;29138 R004.1589;29271 R004.1568;31408 R005.1600;31475 R004.1569;31770 R004.1590;31849 R004.1570;33375 R005.1606;33453 R004.1575;33933 R004.1593;33984 R004.1576;34069 R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-375359) 33554432, degreeTerms% "06410 1;06412 -1;21868 -1;22282 -1;24238 -1;24365 -1;25784 -1;25921 -1;26653 -1;26906 -1;26163 -1;26319 -1;27015 -1;27120 -1;30520 -1;30587 -1;31018 -1;31097 -1;32211 -1;32277 -1;32709 -1;32787 -1;33162 -1;33240 -1;33832 -1;33887 -1;33375 -1;33453 -1;33933 -1;33984 -1;34069 -1;34160 -1;34251 -1;34356 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06412 R004.1546;21868 R005.1607;22282 R004.1555;24238 R004.1583;24365 R004.1556;25784 R004.1597;25921 R004.1557;26653 R004.1584;26906 R004.1558;26163 R005.1604;26319 R004.1559;27015 R005.1610;27120 R004.1560;30520 R004.1598;30587 R004.1561;31018 R004.1586;31097 R004.1562;32211 R005.1608;32277 R004.1571;32709 R004.1591;32787 R004.1572;33162 R005.1601;33240 R004.1573;33832 R004.1592;33887 R004.1574;33375 R005.1606;33453 R004.1575;33933 R004.1593;33984 R004.1576;34069 R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06410 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-137699) 16777216, degreeTerms% "06410 1;06411 -1;24716 -1;25194 -1;24936 -1;25394 -1;27730 -1;28369 -1;27873 -1;29041 -1;28479 -1;28590 -1;29138 -1;29271 -1;31408 -1;31475 -1;31770 -1;31849 -1;32211 -1;32277 -1;32709 -1;32787 -1;33162 -1;33240 -1;33832 -1;33887 -1;33375 -1;33453 -1;33933 -1;33984 -1;34069 -1;34160 -1;34251 -1;34356 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06411 R004.1546;24716 R005.1609;25194 R004.1563;24936 R004.1587;25394 R004.1564;27730 R004.1599;28369 R004.1565;27873 R004.1588;29041 R004.1566;28479 R005.1605;28590 R004.1567;29138 R004.1589;29271 R004.1568;31408 R005.1600;31475 R004.1569;31770 R004.1590;31849 R004.1570;32211 R005.1608;32277 R004.1571;32709 R004.1591;32787 R004.1572;33162 R005.1601;33240 R004.1573;33832 R004.1592;33887 R004.1574;33375 R005.1606;33453 R004.1575;33933 R004.1593;33984 R004.1576;34069 R005.1602;34160 R004.1577;34251 R004.1594;34356 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-231025) 33554432, degreeTerms% "02892 1;02896 -1;06423 -1;07903 -1;10239 -1;10778 -1;10438 -1;11292 -1;13648 -1;14087 -1;12599 -1;13224 -1;13712 -1;14161 -1;14701 -1;14932 -1;15187 -1;15349 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02896 P000.0048;06423 P000.0065;07903 P000.0050;10239 P000.0087;10778 P000.0052;10438 P000.0067;11292 P000.0054;13648 P000.0088;14087 P000.0056;12599 P000.0089;13224 P000.0058;13712 P000.0070;14161 P000.0060;14701 P000.0090;14932 P000.0062;15187 P000.0072;15349 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-520507) 67108864, degreeTerms% "02892 1;02901 -1;05731 -1;07903 -1;07946 -1;10778 -1;10096 -1;11292 -1;13174 -1;14087 -1;10127 -1;13224 -1;11384 -1;14161 -1;14620 -1;14932 -1;15012 -1;15349 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02901 P000.0048;05731 P000.0049;07903 P000.0050;07946 P000.0051;10778 P000.0052;10096 P000.0053;11292 P000.0054;13174 P000.0055;14087 P000.0056;10127 P000.0083;13224 P000.0058;11384 P000.0059;14161 P000.0060;14620 P000.0061;14932 P000.0062;15012 P000.0063;15349 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-121549) 33554432, degreeTerms% "02892 1;02895 -1;06610 -1;10239 -1;07946 -1;10778 -1;12626 -1;13648 -1;13174 -1;14087 -1;10673 -1;13712 -1;11384 -1;14161 -1;14821 -1;15187 -1;15012 -1;15349 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02895 P000.0048;06610 P000.0073;07946 P000.0051;10239 P000.0087;10778 P000.0052;12626 P000.0074;13174 P000.0055;13648 P000.0088;14087 P000.0056;10673 P000.0075;11384 P000.0059;13712 P000.0070;14161 P000.0060;14821 P000.0076;15012 P000.0063;15187 P000.0072;15349 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-15737) 4194304, degreeTerms% "02892 1;02894 -1;08835 -1;10438 -1;10096 -1;11292 -1;12626 -1;13648 -1;13174 -1;14087 -1;13554 -1;14701 -1;14620 -1;14932 -1;14821 -1;15187 -1;15012 -1;15349 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02894 P000.0048;08835 P000.0077;10096 P000.0053;10438 P000.0067;11292 P000.0054;12626 P000.0074;13174 P000.0055;13648 P000.0088;14087 P000.0056;13554 P000.0086;14620 P000.0061;14701 P000.0090;14932 P000.0062;14821 P000.0076;15012 P000.0063;15187 P000.0072;15349 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02892 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (49173) 67108864, degreeTerms% "02892 1;02893 -1;08736 -1;12599 -1;10127 -1;13224 -1;10673 -1;13712 -1;11384 -1;14161 -1;13554 -1;14701 -1;14620 -1;14932 -1;14821 -1;15187 -1;15012 -1;15349 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02893 P000.0048;08736 P000.0079;10127 P000.0083;12599 P000.0089;13224 P000.0058;10673 P000.0075;11384 P000.0059;13712 P000.0070;14161 P000.0060;13554 P000.0086;14620 P000.0061;14701 P000.0090;14932 P000.0062;14821 P000.0076;15012 P000.0063;15187 P000.0072;15349 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-120657) 16777216, degreeTerms% "06417 1;06423 -1;16581 -1;17354 -1;18681 -1;19663 -1;18739 -1;19762 -1;23013 -1;23372 -1;22272 -1;24366 -1;25923 -1;26908 -1;26318 -1;27121 -1;30588 -1;31098 -1;25195 -1;25396 -1;28371 -1;29043 -1;28592 -1;29273 -1;31477 -1;31851 -1;32278 -1;32788 -1;33241 -1;33888 -1;33454 -1;33985 -1;34161 -1;34357 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06423 R004.1546;16581 R004.1547;17354 R004.1548;18681 R004.1549;19663 R004.1550;18739 R004.1551;19762 R004.1552;23013 R004.1553;23372 R004.1554;22272 R004.1555;24366 R004.1556;25923 R004.1557;26908 R004.1558;26318 R004.1559;27121 R004.1560;30588 R004.1561;31098 R004.1562;25195 R004.1563;25396 R004.1564;28371 R004.1565;29043 R004.1566;28592 R004.1567;29273 R004.1568;31477 R004.1569;31851 R004.1570;32278 R004.1571;32788 R004.1572;33241 R004.1573;33888 R004.1574;33454 R004.1575;33985 R004.1576;34161 R004.1577;34357 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (440229) 67108864, degreeTerms% "06417 1;06422 -1;16975 -1;17354 -1;19468 -1;19663 -1;19552 -1;19762 -1;23282 -1;23372 -1;24238 -1;24366 -1;26654 -1;26908 -1;27015 -1;27121 -1;31019 -1;31098 -1;24938 -1;25396 -1;27875 -1;29043 -1;29140 -1;29273 -1;31772 -1;31851 -1;32710 -1;32788 -1;33833 -1;33888 -1;33934 -1;33985 -1;34252 -1;34357 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06422 R004.1546;16975 R004.1579;17354 R004.1548;19468 R004.1580;19663 R004.1550;19552 R004.1581;19762 R004.1552;23282 R004.1582;23372 R004.1554;24238 R005.1611;24366 R004.1556;26654 R004.1584;26908 R004.1558;27015 R004.1585;27121 R004.1560;31019 R004.1586;31098 R004.1562;24938 R004.1587;25396 R004.1564;27875 R004.1588;29043 R004.1566;29140 R004.1589;29273 R004.1568;31772 R004.1590;31851 R004.1570;32710 R004.1591;32788 R004.1572;33833 R004.1592;33888 R004.1574;33934 R004.1593;33985 R004.1576;34252 R004.1594;34357 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-9293) 1048576, degreeTerms% "06417 1;06421 -1;18412 -1;18681 -1;19468 -1;19663 -1;22756 -1;23013 -1;23282 -1;23372 -1;25794 -1;25923 -1;26654 -1;26908 -1;30521 -1;30588 -1;31019 -1;31098 -1;27732 -1;28371 -1;27875 -1;29043 -1;31410 -1;31477 -1;31772 -1;31851 -1;33163 -1;33241 -1;33833 -1;33888 -1;34070 -1;34161 -1;34252 -1;34357 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06421 R004.1546;18412 R004.1595;18681 R004.1549;19468 R004.1580;19663 R004.1550;22756 R004.1596;23013 R004.1553;23282 R004.1582;23372 R004.1554;25794 R004.1597;25923 R004.1557;26654 R004.1584;26908 R004.1558;30521 R004.1598;30588 R004.1561;31019 R004.1586;31098 R004.1562;27732 R004.1599;28371 R004.1565;27875 R004.1588;29043 R004.1566;31410 R005.1600;31477 R004.1569;31772 R004.1590;31851 R004.1570;33163 R005.1601;33241 R004.1573;33833 R004.1592;33888 R004.1574;34070 R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-52521) 33554432, degreeTerms% "06417 1;06420 -1;18514 -1;18739 -1;19552 -1;19762 -1;22756 -1;23013 -1;23282 -1;23372 -1;26162 -1;26318 -1;27015 -1;27121 -1;30521 -1;30588 -1;31019 -1;31098 -1;28481 -1;28592 -1;29140 -1;29273 -1;31410 -1;31477 -1;31772 -1;31851 -1;33376 -1;33454 -1;33934 -1;33985 -1;34070 -1;34161 -1;34252 -1;34357 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06420 R004.1546;18514 R005.1603;18739 R004.1551;19552 R004.1581;19762 R004.1552;22756 R004.1596;23013 R004.1553;23282 R004.1582;23372 R004.1554;26162 R005.1604;26318 R004.1559;27015 R004.1585;27121 R004.1560;30521 R004.1598;30588 R004.1561;31019 R004.1586;31098 R004.1562;28481 R005.1605;28592 R004.1567;29140 R004.1589;29273 R004.1568;31410 R005.1600;31477 R004.1569;31772 R004.1590;31851 R004.1570;33376 R005.1606;33454 R004.1575;33934 R004.1593;33985 R004.1576;34070 R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-59443) 67108864, degreeTerms% "06417 1;06419 -1;21859 -1;22272 -1;24238 -1;24366 -1;25794 -1;25923 -1;26654 -1;26908 -1;26162 -1;26318 -1;27015 -1;27121 -1;30521 -1;30588 -1;31019 -1;31098 -1;32212 -1;32278 -1;32710 -1;32788 -1;33163 -1;33241 -1;33833 -1;33888 -1;33376 -1;33454 -1;33934 -1;33985 -1;34070 -1;34161 -1;34252 -1;34357 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06419 R004.1546;21859 R005.1607;22272 R004.1555;24238 R005.1611;24366 R004.1556;25794 R004.1597;25923 R004.1557;26654 R004.1584;26908 R004.1558;26162 R005.1604;26318 R004.1559;27015 R004.1585;27121 R004.1560;30521 R004.1598;30588 R004.1561;31019 R004.1586;31098 R004.1562;32212 R005.1608;32278 R004.1571;32710 R004.1591;32788 R004.1572;33163 R005.1601;33241 R004.1573;33833 R004.1592;33888 R004.1574;33376 R005.1606;33454 R004.1575;33934 R004.1593;33985 R004.1576;34070 R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06417 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2142057) 67108864, degreeTerms% "06417 1;06418 -1;24717 -1;25195 -1;24938 -1;25396 -1;27732 -1;28371 -1;27875 -1;29043 -1;28481 -1;28592 -1;29140 -1;29273 -1;31410 -1;31477 -1;31772 -1;31851 -1;32212 -1;32278 -1;32710 -1;32788 -1;33163 -1;33241 -1;33833 -1;33888 -1;33376 -1;33454 -1;33934 -1;33985 -1;34070 -1;34161 -1;34252 -1;34357 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06418 R004.1546;24717 R005.1609;25195 R004.1563;24938 R004.1587;25396 R004.1564;27732 R004.1599;28371 R004.1565;27875 R004.1588;29043 R004.1566;28481 R005.1605;28592 R004.1567;29140 R004.1589;29273 R004.1568;31410 R005.1600;31477 R004.1569;31772 R004.1590;31851 R004.1570;32212 R005.1608;32278 R004.1571;32710 R004.1591;32788 R004.1572;33163 R005.1601;33241 R004.1573;33833 R004.1592;33888 R004.1574;33376 R005.1606;33454 R004.1575;33934 R004.1593;33985 R004.1576;34070 R005.1602;34161 R004.1577;34252 R004.1594;34357 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (289611) 67108864, degreeTerms% "06424 1;06430 -1;16582 -1;17355 -1;18682 -1;19664 -1;18740 -1;19763 -1;23014 -1;23373 -1;22284 -1;24367 -1;25924 -1;26909 -1;26320 -1;27122 -1;30589 -1;31099 -1;25193 -1;25395 -1;28370 -1;29042 -1;28591 -1;29272 -1;31476 -1;31850 -1;32279 -1;32789 -1;33242 -1;33889 -1;33455 -1;33986 -1;34162 -1;34358 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06430 R004.1546;16582 R004.1547;17355 R004.1548;18682 R004.1549;19664 R004.1550;18740 R004.1551;19763 R004.1552;23014 R004.1553;23373 R004.1554;22284 R004.1555;24367 R004.1556;25924 R004.1557;26909 R004.1558;26320 R004.1559;27122 R004.1560;30589 R004.1561;31099 R004.1562;25193 R004.1563;25395 R004.1564;28370 R004.1565;29042 R004.1566;28591 R004.1567;29272 R004.1568;31476 R004.1569;31850 R004.1570;32279 R004.1571;32789 R004.1572;33242 R004.1573;33889 R004.1574;33455 R004.1575;33986 R004.1576;34162 R004.1577;34358 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (286515) 33554432, degreeTerms% "06424 1;06429 -1;16976 -1;17355 -1;19469 -1;19664 -1;19553 -1;19763 -1;23283 -1;23373 -1;24239 -1;24367 -1;26655 -1;26909 -1;27016 -1;27122 -1;31020 -1;31099 -1;24937 -1;25395 -1;27874 -1;29042 -1;29139 -1;29272 -1;31771 -1;31850 -1;32711 -1;32789 -1;33834 -1;33889 -1;33935 -1;33986 -1;34253 -1;34358 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06429 R004.1546;16976 R004.1579;17355 R004.1548;19469 R004.1580;19664 R004.1550;19553 R004.1581;19763 R004.1552;23283 R004.1582;23373 R004.1554;24239 R004.1583;24367 R004.1556;26655 R004.1584;26909 R004.1558;27016 R004.1585;27122 R004.1560;31020 R004.1586;31099 R004.1562;24937 R004.1587;25395 R004.1564;27874 R004.1588;29042 R004.1566;29139 R004.1589;29272 R004.1568;31771 R004.1590;31850 R004.1570;32711 R004.1591;32789 R004.1572;33834 R004.1592;33889 R004.1574;33935 R004.1593;33986 R004.1576;34253 R004.1594;34358 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-59499) 8388608, degreeTerms% "06424 1;06428 -1;18413 -1;18682 -1;19469 -1;19664 -1;22757 -1;23014 -1;23283 -1;23373 -1;25795 -1;25924 -1;26655 -1;26909 -1;30522 -1;30589 -1;31020 -1;31099 -1;27731 -1;28370 -1;27874 -1;29042 -1;31409 -1;31476 -1;31771 -1;31850 -1;33164 -1;33242 -1;33834 -1;33889 -1;34071 -1;34162 -1;34253 -1;34358 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06428 R004.1546;18413 R004.1595;18682 R004.1549;19469 R004.1580;19664 R004.1550;22757 R004.1596;23014 R004.1553;23283 R004.1582;23373 R004.1554;25795 R004.1597;25924 R004.1557;26655 R004.1584;26909 R004.1558;30522 R004.1598;30589 R004.1561;31020 R004.1586;31099 R004.1562;27731 R004.1599;28370 R004.1565;27874 R004.1588;29042 R004.1566;31409 R005.1600;31476 R004.1569;31771 R004.1590;31850 R004.1570;33164 R005.1601;33242 R004.1573;33834 R004.1592;33889 R004.1574;34071 R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-27635) 16777216, degreeTerms% "06424 1;06427 -1;18515 -1;18740 -1;19553 -1;19763 -1;22757 -1;23014 -1;23283 -1;23373 -1;26164 -1;26320 -1;27016 -1;27122 -1;30522 -1;30589 -1;31020 -1;31099 -1;28480 -1;28591 -1;29139 -1;29272 -1;31409 -1;31476 -1;31771 -1;31850 -1;33377 -1;33455 -1;33935 -1;33986 -1;34071 -1;34162 -1;34253 -1;34358 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06427 R004.1546;18515 R005.1603;18740 R004.1551;19553 R004.1581;19763 R004.1552;22757 R004.1596;23014 R004.1553;23283 R004.1582;23373 R004.1554;26164 R005.1604;26320 R004.1559;27016 R004.1585;27122 R004.1560;30522 R004.1598;30589 R004.1561;31020 R004.1586;31099 R004.1562;28480 R005.1605;28591 R004.1567;29139 R004.1589;29272 R004.1568;31409 R005.1600;31476 R004.1569;31771 R004.1590;31850 R004.1570;33377 R005.1606;33455 R004.1575;33935 R004.1593;33986 R004.1576;34071 R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1339) 67108864, degreeTerms% "06424 1;06426 -1;21869 -1;22284 -1;24239 -1;24367 -1;25795 -1;25924 -1;26655 -1;26909 -1;26164 -1;26320 -1;27016 -1;27122 -1;30522 -1;30589 -1;31020 -1;31099 -1;32213 -1;32279 -1;32711 -1;32789 -1;33164 -1;33242 -1;33834 -1;33889 -1;33377 -1;33455 -1;33935 -1;33986 -1;34071 -1;34162 -1;34253 -1;34358 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06426 R004.1546;21869 R005.1607;22284 R004.1555;24239 R004.1583;24367 R004.1556;25795 R004.1597;25924 R004.1557;26655 R004.1584;26909 R004.1558;26164 R005.1604;26320 R004.1559;27016 R004.1585;27122 R004.1560;30522 R004.1598;30589 R004.1561;31020 R004.1586;31099 R004.1562;32213 R005.1608;32279 R004.1571;32711 R004.1591;32789 R004.1572;33164 R005.1601;33242 R004.1573;33834 R004.1592;33889 R004.1574;33377 R005.1606;33455 R004.1575;33935 R004.1593;33986 R004.1576;34071 R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06424 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (13287) 16777216, degreeTerms% "06424 1;06425 -1;24715 -1;25193 -1;24937 -1;25395 -1;27731 -1;28370 -1;27874 -1;29042 -1;28480 -1;28591 -1;29139 -1;29272 -1;31409 -1;31476 -1;31771 -1;31850 -1;32213 -1;32279 -1;32711 -1;32789 -1;33164 -1;33242 -1;33834 -1;33889 -1;33377 -1;33455 -1;33935 -1;33986 -1;34071 -1;34162 -1;34253 -1;34358 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06425 R004.1546;24715 R005.1609;25193 R004.1563;24937 R004.1587;25395 R004.1564;27731 R004.1599;28370 R004.1565;27874 R004.1588;29042 R004.1566;28480 R005.1605;28591 R004.1567;29139 R004.1589;29272 R004.1568;31409 R005.1600;31476 R004.1569;31771 R004.1590;31850 R004.1570;32213 R005.1608;32279 R004.1571;32711 R004.1591;32789 R004.1572;33164 R005.1601;33242 R004.1573;33834 R004.1592;33889 R004.1574;33377 R005.1606;33455 R004.1575;33935 R004.1593;33986 R004.1576;34071 R005.1602;34162 R004.1577;34253 R004.1594;34358 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (31195) 33554432, degreeTerms% "02810 1;02813 -1;06437 -1;07877 -1;10224 -1;10736 -1;10452 -1;11273 -1;13633 -1;14062 -1;12597 -1;13148 -1;13632 -1;14061 -1;14700 -1;14904 -1;15135 -1;15297 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02813 P000.0048;06437 P000.0073;07877 P000.0051;10224 P000.0066;10736 P000.0052;12597 P000.0074;13148 P000.0055;13632 P000.0068;14061 P000.0056;10452 P000.0075;11273 P000.0059;13633 P000.0070;14062 P000.0060;14700 P000.0076;14904 P000.0082;15135 P000.0072;15297 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07344
end
end

/- ENReplay.Batches.Degree.B0115 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows07360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-128989) 8388608, degreeTerms% "02810 1;02817 -1;05696 -1;07877 -1;07876 -1;10736 -1;10068 -1;11273 -1;13149 -1;14062 -1;10066 -1;13148 -1;11271 -1;14061 -1;14612 -1;14904 -1;14901 -1;15297 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02817 P000.0048;05696 P000.0049;07876 P000.0050;07877 P000.0051;10736 P000.0052;10066 P000.0053;11271 P000.0054;13148 P000.0055;14061 P000.0056;10068 P000.0057;13149 P000.0058;11273 P000.0059;14062 P000.0060;14612 P000.0081;14901 P000.0062;14904 P000.0082;15297 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-100531) 33554432, degreeTerms% "02810 1;02814 -1;06435 -1;10224 -1;07876 -1;10736 -1;12598 -1;13633 -1;13149 -1;14062 -1;10449 -1;13632 -1;11271 -1;14061 -1;14697 -1;15135 -1;14901 -1;15297 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02814 P000.0080;06435 P000.0065;07876 P000.0050;10224 P000.0066;10736 P000.0052;10449 P000.0067;11271 P000.0054;13632 P000.0068;14061 P000.0056;12598 P000.0069;13149 P000.0058;13633 P000.0070;14062 P000.0060;14697 P000.0071;14901 P000.0062;15135 P000.0072;15297 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-24785) 4194304, degreeTerms% "02810 1;02811 -1;08814 -1;10452 -1;10068 -1;11273 -1;12598 -1;13633 -1;13149 -1;14062 -1;13608 -1;14700 -1;14612 -1;14904 -1;14697 -1;15135 -1;14901 -1;15297 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02811 P000.0048;08814 P000.0079;10068 P000.0057;12598 P000.0069;13149 P000.0058;10452 P000.0075;11273 P000.0059;13633 P000.0070;14062 P000.0060;13608 P000.0078;14612 P000.0081;14697 P000.0071;14901 P000.0062;14700 P000.0076;14904 P000.0082;15135 P000.0072;15297 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02810 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-49525) 16777216, degreeTerms% "02810 1;02812 -1;08813 -1;12597 -1;10066 -1;13148 -1;10449 -1;13632 -1;11271 -1;14061 -1;13608 -1;14700 -1;14612 -1;14904 -1;14697 -1;15135 -1;14901 -1;15297 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02812 P000.0048;08813 P000.0077;10066 P000.0053;10449 P000.0067;11271 P000.0054;12597 P000.0074;13148 P000.0055;13632 P000.0068;14061 P000.0056;13608 P000.0078;14612 P000.0081;14697 P000.0071;14901 P000.0062;14700 P000.0076;14904 P000.0082;15135 P000.0072;15297 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-173663) 33554432, degreeTerms% "06431 1;06437 -1;16583 -1;17356 -1;18683 -1;19665 -1;18742 -1;19765 -1;23015 -1;23374 -1;22287 -1;24368 -1;25925 -1;26910 -1;26323 -1;27125 -1;30590 -1;31101 -1;25196 -1;25393 -1;28372 -1;29040 -1;28594 -1;29276 -1;31478 -1;31853 -1;32282 -1;32793 -1;33246 -1;33894 -1;33460 -1;33992 -1;34163 -1;34359 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06437 R004.1546;16583 R004.1547;17356 R004.1548;18683 R004.1549;19665 R004.1550;18742 R004.1551;19765 R004.1552;23015 R004.1553;23374 R004.1554;22287 R004.1555;24368 R004.1556;25925 R004.1557;26910 R004.1558;26323 R004.1559;27125 R004.1560;30590 R004.1561;31101 R004.1562;25196 R004.1563;25393 R005.1612;28372 R004.1565;29040 R005.1613;28594 R004.1567;29276 R004.1568;31478 R004.1569;31853 R004.1570;32282 R004.1571;32793 R004.1572;33246 R004.1573;33894 R004.1574;33460 R004.1575;33992 R004.1576;34163 R004.1577;34359 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1327711) 67108864, degreeTerms% "06431 1;06436 -1;16970 -1;17356 -1;19470 -1;19665 -1;19555 -1;19765 -1;23284 -1;23374 -1;24240 -1;24368 -1;26656 -1;26910 -1;27018 -1;27125 -1;31022 -1;31101 -1;24932 -1;25393 -1;27869 -1;29040 -1;29143 -1;29276 -1;31774 -1;31853 -1;32715 -1;32793 -1;33839 -1;33894 -1;33941 -1;33992 -1;34254 -1;34359 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06436 R004.1546;16970 R004.1579;17356 R004.1548;19470 R004.1580;19665 R004.1550;19555 R004.1581;19765 R004.1552;23284 R004.1582;23374 R004.1554;24240 R004.1583;24368 R004.1556;26656 R004.1584;26910 R004.1558;27018 R005.1610;27125 R004.1560;31022 R004.1586;31101 R004.1562;24932 R004.1587;25393 R005.1612;27869 R004.1588;29040 R005.1613;29143 R004.1589;29276 R004.1568;31774 R004.1590;31853 R004.1570;32715 R004.1591;32793 R004.1572;33839 R004.1592;33894 R004.1574;33941 R004.1593;33992 R004.1576;34254 R004.1594;34359 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (23079) 33554432, degreeTerms% "06431 1;06435 -1;18414 -1;18683 -1;19470 -1;19665 -1;22758 -1;23015 -1;23284 -1;23374 -1;25796 -1;25925 -1;26656 -1;26910 -1;30523 -1;30590 -1;31022 -1;31101 -1;27727 -1;28372 -1;27869 -1;29040 -1;31411 -1;31478 -1;31774 -1;31853 -1;33168 -1;33246 -1;33839 -1;33894 -1;34072 -1;34163 -1;34254 -1;34359 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06435 R004.1546;18414 R004.1595;18683 R004.1549;19470 R004.1580;19665 R004.1550;22758 R004.1596;23015 R004.1553;23284 R004.1582;23374 R004.1554;25796 R004.1597;25925 R004.1557;26656 R004.1584;26910 R004.1558;30523 R004.1598;30590 R004.1561;31022 R004.1586;31101 R004.1562;27727 R004.1599;28372 R004.1565;27869 R004.1588;29040 R005.1613;31411 R005.1600;31478 R004.1569;31774 R004.1590;31853 R004.1570;33168 R005.1601;33246 R004.1573;33839 R004.1592;33894 R004.1574;34072 R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-56881) 33554432, degreeTerms% "06431 1;06434 -1;18519 -1;18742 -1;19555 -1;19765 -1;22758 -1;23015 -1;23284 -1;23374 -1;26169 -1;26323 -1;27018 -1;27125 -1;30523 -1;30590 -1;31022 -1;31101 -1;28483 -1;28594 -1;29143 -1;29276 -1;31411 -1;31478 -1;31774 -1;31853 -1;33382 -1;33460 -1;33941 -1;33992 -1;34072 -1;34163 -1;34254 -1;34359 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06434 R004.1546;18519 R005.1603;18742 R004.1551;19555 R004.1581;19765 R004.1552;22758 R004.1596;23015 R004.1553;23284 R004.1582;23374 R004.1554;26169 R005.1604;26323 R004.1559;27018 R005.1610;27125 R004.1560;30523 R004.1598;30590 R004.1561;31022 R004.1586;31101 R004.1562;28483 R005.1605;28594 R004.1567;29143 R004.1589;29276 R004.1568;31411 R005.1600;31478 R004.1569;31774 R004.1590;31853 R004.1570;33382 R005.1606;33460 R004.1575;33941 R004.1593;33992 R004.1576;34072 R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-560107) 67108864, degreeTerms% "06431 1;06433 -1;21872 -1;22287 -1;24240 -1;24368 -1;25796 -1;25925 -1;26656 -1;26910 -1;26169 -1;26323 -1;27018 -1;27125 -1;30523 -1;30590 -1;31022 -1;31101 -1;32216 -1;32282 -1;32715 -1;32793 -1;33168 -1;33246 -1;33839 -1;33894 -1;33382 -1;33460 -1;33941 -1;33992 -1;34072 -1;34163 -1;34254 -1;34359 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06433 R004.1546;21872 R005.1607;22287 R004.1555;24240 R004.1583;24368 R004.1556;25796 R004.1597;25925 R004.1557;26656 R004.1584;26910 R004.1558;26169 R005.1604;26323 R004.1559;27018 R005.1610;27125 R004.1560;30523 R004.1598;30590 R004.1561;31022 R004.1586;31101 R004.1562;32216 R005.1608;32282 R004.1571;32715 R004.1591;32793 R004.1572;33168 R005.1601;33246 R004.1573;33839 R004.1592;33894 R004.1574;33382 R005.1606;33460 R004.1575;33941 R004.1593;33992 R004.1576;34072 R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06431 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-72235) 4194304, degreeTerms% "06431 1;06432 -1;24712 -1;25196 -1;24932 -1;25393 -1;27727 -1;28372 -1;27869 -1;29040 -1;28483 -1;28594 -1;29143 -1;29276 -1;31411 -1;31478 -1;31774 -1;31853 -1;32216 -1;32282 -1;32715 -1;32793 -1;33168 -1;33246 -1;33839 -1;33894 -1;33382 -1;33460 -1;33941 -1;33992 -1;34072 -1;34163 -1;34254 -1;34359 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06432 R004.1546;24712 R005.1609;25196 R004.1563;24932 R004.1587;25393 R005.1612;27727 R004.1599;28372 R004.1565;27869 R004.1588;29040 R005.1613;28483 R005.1605;28594 R004.1567;29143 R004.1589;29276 R004.1568;31411 R005.1600;31478 R004.1569;31774 R004.1590;31853 R004.1570;32216 R005.1608;32282 R004.1571;32715 R004.1591;32793 R004.1572;33168 R005.1601;33246 R004.1573;33839 R004.1592;33894 R004.1574;33382 R005.1606;33460 R004.1575;33941 R004.1593;33992 R004.1576;34072 R005.1602;34163 R004.1577;34254 R004.1594;34359 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-20773) 2097152, degreeTerms% "02829 1;02833 -1;06444 -1;07883 -1;10231 -1;10750 -1;10445 -1;11266 -1;13640 -1;14068 -1;12661 -1;13205 -1;13679 -1;14126 -1;14693 -1;14897 -1;15142 -1;15304 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02833 P000.0048;06444 P000.0065;07883 P000.0050;10231 P000.0066;10750 P000.0052;10445 P000.0067;11266 P000.0054;13640 P000.0068;14068 P000.0056;12661 P000.0069;13205 P000.0058;13679 P000.0070;14126 P000.0060;14693 P000.0071;14897 P000.0062;15142 P000.0072;15304 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-123283) 33554432, degreeTerms% "02829 1;02838 -1;05703 -1;07883 -1;07927 -1;10750 -1;10061 -1;11266 -1;13156 -1;14068 -1;10120 -1;13205 -1;11356 -1;14126 -1;14608 -1;14897 -1;14970 -1;15304 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02838 P000.0048;05703 P000.0049;07883 P000.0050;07927 P000.0051;10750 P000.0052;10061 P000.0091;11266 P000.0054;13156 P000.0055;14068 P000.0056;10120 P000.0083;13205 P000.0058;11356 P000.0059;14126 P000.0060;14608 P000.0084;14897 P000.0062;14970 P000.0063;15304 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-36003) 33554432, degreeTerms% "02829 1;02832 -1;06603 -1;10231 -1;07927 -1;10750 -1;12605 -1;13640 -1;13156 -1;14068 -1;10666 -1;13679 -1;11356 -1;14126 -1;14789 -1;15142 -1;14970 -1;15304 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02832 P000.0048;06603 P000.0073;07927 P000.0051;10231 P000.0066;10750 P000.0052;12605 P000.0074;13156 P000.0055;13640 P000.0068;14068 P000.0056;10666 P000.0075;11356 P000.0059;13679 P000.0070;14126 P000.0060;14789 P000.0076;14970 P000.0063;15142 P000.0072;15304 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-876791) 67108864, degreeTerms% "02829 1;02831 -1;08681 -1;10445 -1;10061 -1;11266 -1;12605 -1;13640 -1;13156 -1;14068 -1;13501 -1;14693 -1;14608 -1;14897 -1;14789 -1;15142 -1;14970 -1;15304 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02831 P000.0048;08681 P000.0077;10061 P000.0091;10445 P000.0067;11266 P000.0054;12605 P000.0074;13156 P000.0055;13640 P000.0068;14068 P000.0056;13501 P000.0078;14608 P000.0084;14693 P000.0071;14897 P000.0062;14789 P000.0076;14970 P000.0063;15142 P000.0072;15304 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02829 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-435503) 33554432, degreeTerms% "02829 1;02830 -1;08848 -1;12661 -1;10120 -1;13205 -1;10666 -1;13679 -1;11356 -1;14126 -1;13501 -1;14693 -1;14608 -1;14897 -1;14789 -1;15142 -1;14970 -1;15304 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02830 P000.0048;08848 P000.0079;10120 P000.0083;12661 P000.0069;13205 P000.0058;10666 P000.0075;11356 P000.0059;13679 P000.0070;14126 P000.0060;13501 P000.0078;14608 P000.0084;14693 P000.0071;14897 P000.0062;14789 P000.0076;14970 P000.0063;15142 P000.0072;15304 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-40915) 33554432, degreeTerms% "06438 1;06444 -1;16584 -1;17357 -1;18684 -1;19667 -1;18741 -1;19764 -1;23016 -1;23375 -1;22288 -1;24370 -1;25927 -1;26913 -1;26321 -1;27124 -1;30591 -1;31102 -1;25197 -1;25395 -1;28373 -1;29042 -1;28593 -1;29275 -1;31479 -1;31854 -1;32283 -1;32794 -1;33247 -1;33895 -1;33459 -1;33991 -1;34164 -1;34360 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06444 R004.1546;16584 R004.1547;17357 R004.1548;18684 R004.1549;19667 R004.1550;18741 R004.1551;19764 R004.1552;23016 R004.1553;23375 R004.1554;22288 R004.1555;24370 R004.1556;25927 R004.1557;26913 R004.1558;26321 R004.1559;27124 R004.1560;30591 R004.1561;31102 R004.1562;25197 R004.1563;25395 R005.1612;28373 R004.1565;29042 R005.1613;28593 R004.1567;29275 R004.1568;31479 R004.1569;31854 R004.1570;32283 R004.1571;32794 R004.1572;33247 R004.1573;33895 R004.1574;33459 R004.1575;33991 R004.1576;34164 R004.1577;34360 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-545201) 67108864, degreeTerms% "06438 1;06443 -1;16971 -1;17357 -1;19471 -1;19667 -1;19554 -1;19764 -1;23285 -1;23375 -1;24241 -1;24370 -1;26659 -1;26913 -1;27017 -1;27124 -1;31023 -1;31102 -1;24934 -1;25395 -1;27871 -1;29042 -1;29142 -1;29275 -1;31775 -1;31854 -1;32716 -1;32794 -1;33840 -1;33895 -1;33940 -1;33991 -1;34255 -1;34360 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06443 R004.1546;16971 R004.1579;17357 R004.1548;19471 R004.1580;19667 R004.1550;19554 R004.1581;19764 R004.1552;23285 R004.1582;23375 R004.1554;24241 R005.1611;24370 R004.1556;26659 R004.1584;26913 R004.1558;27017 R004.1585;27124 R004.1560;31023 R004.1586;31102 R004.1562;24934 R004.1587;25395 R005.1612;27871 R004.1588;29042 R005.1613;29142 R004.1589;29275 R004.1568;31775 R004.1590;31854 R004.1570;32716 R004.1591;32794 R004.1572;33840 R004.1592;33895 R004.1574;33940 R004.1593;33991 R004.1576;34255 R004.1594;34360 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-382501) 67108864, degreeTerms% "06438 1;06442 -1;18417 -1;18684 -1;19471 -1;19667 -1;22759 -1;23016 -1;23285 -1;23375 -1;25800 -1;25927 -1;26659 -1;26913 -1;30524 -1;30591 -1;31023 -1;31102 -1;27728 -1;28373 -1;27871 -1;29042 -1;31412 -1;31479 -1;31775 -1;31854 -1;33169 -1;33247 -1;33840 -1;33895 -1;34073 -1;34164 -1;34255 -1;34360 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06442 R004.1546;18417 R004.1595;18684 R004.1549;19471 R004.1580;19667 R004.1550;22759 R004.1596;23016 R004.1553;23285 R004.1582;23375 R004.1554;25800 R004.1597;25927 R004.1557;26659 R004.1584;26913 R004.1558;30524 R004.1598;30591 R004.1561;31023 R004.1586;31102 R004.1562;27728 R004.1599;28373 R004.1565;27871 R004.1588;29042 R005.1613;31412 R005.1600;31479 R004.1569;31775 R004.1590;31854 R004.1570;33169 R005.1601;33247 R004.1573;33840 R004.1592;33895 R004.1574;34073 R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-122945) 67108864, degreeTerms% "06438 1;06441 -1;18516 -1;18741 -1;19554 -1;19764 -1;22759 -1;23016 -1;23285 -1;23375 -1;26165 -1;26321 -1;27017 -1;27124 -1;30524 -1;30591 -1;31023 -1;31102 -1;28482 -1;28593 -1;29142 -1;29275 -1;31412 -1;31479 -1;31775 -1;31854 -1;33381 -1;33459 -1;33940 -1;33991 -1;34073 -1;34164 -1;34255 -1;34360 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06441 R004.1546;18516 R005.1603;18741 R004.1551;19554 R004.1581;19764 R004.1552;22759 R004.1596;23016 R004.1553;23285 R004.1582;23375 R004.1554;26165 R005.1604;26321 R004.1559;27017 R004.1585;27124 R004.1560;30524 R004.1598;30591 R004.1561;31023 R004.1586;31102 R004.1562;28482 R005.1605;28593 R004.1567;29142 R004.1589;29275 R004.1568;31412 R005.1600;31479 R004.1569;31775 R004.1590;31854 R004.1570;33381 R005.1606;33459 R004.1575;33940 R004.1593;33991 R004.1576;34073 R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-161031) 67108864, degreeTerms% "06438 1;06440 -1;21873 -1;22288 -1;24241 -1;24370 -1;25800 -1;25927 -1;26659 -1;26913 -1;26165 -1;26321 -1;27017 -1;27124 -1;30524 -1;30591 -1;31023 -1;31102 -1;32217 -1;32283 -1;32716 -1;32794 -1;33169 -1;33247 -1;33840 -1;33895 -1;33381 -1;33459 -1;33940 -1;33991 -1;34073 -1;34164 -1;34255 -1;34360 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06440 R004.1546;21873 R005.1607;22288 R004.1555;24241 R005.1611;24370 R004.1556;25800 R004.1597;25927 R004.1557;26659 R004.1584;26913 R004.1558;26165 R005.1604;26321 R004.1559;27017 R004.1585;27124 R004.1560;30524 R004.1598;30591 R004.1561;31023 R004.1586;31102 R004.1562;32217 R005.1608;32283 R004.1571;32716 R004.1591;32794 R004.1572;33169 R005.1601;33247 R004.1573;33840 R004.1592;33895 R004.1574;33381 R005.1606;33459 R004.1575;33940 R004.1593;33991 R004.1576;34073 R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06438 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-20413) 8388608, degreeTerms% "06438 1;06439 -1;24713 -1;25197 -1;24934 -1;25395 -1;27728 -1;28373 -1;27871 -1;29042 -1;28482 -1;28593 -1;29142 -1;29275 -1;31412 -1;31479 -1;31775 -1;31854 -1;32217 -1;32283 -1;32716 -1;32794 -1;33169 -1;33247 -1;33840 -1;33895 -1;33381 -1;33459 -1;33940 -1;33991 -1;34073 -1;34164 -1;34255 -1;34360 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06439 R004.1546;24713 R005.1609;25197 R004.1563;24934 R004.1587;25395 R005.1612;27728 R004.1599;28373 R004.1565;27871 R004.1588;29042 R005.1613;28482 R005.1605;28593 R004.1567;29142 R004.1589;29275 R004.1568;31412 R005.1600;31479 R004.1569;31775 R004.1590;31854 R004.1570;32217 R005.1608;32283 R004.1571;32716 R004.1591;32794 R004.1572;33169 R005.1601;33247 R004.1573;33840 R004.1592;33895 R004.1574;33381 R005.1606;33459 R004.1575;33940 R004.1593;33991 R004.1576;34073 R005.1602;34164 R004.1577;34255 R004.1594;34360 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-96947) 33554432, degreeTerms% "02850 1;02854 -1;06451 -1;07890 -1;10238 -1;10757 -1;10459 -1;11279 -1;13647 -1;14074 -1;12654 -1;13199 -1;13672 -1;14119 -1;14707 -1;14911 -1;15149 -1;15311 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02854 P000.0048;06451 P000.0065;07890 P000.0050;10238 P000.0066;10757 P000.0052;10459 P000.0067;11279 P000.0054;13647 P000.0068;14074 P000.0056;12654 P000.0069;13199 P000.0058;13672 P000.0070;14119 P000.0060;14707 P000.0071;14911 P000.0062;15149 P000.0072;15311 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (10597) 8388608, degreeTerms% "02850 1;02859 -1;05710 -1;07890 -1;07920 -1;10757 -1;10082 -1;11279 -1;13162 -1;14074 -1;10066 -1;13199 -1;11310 -1;14119 -1;14612 -1;14911 -1;14964 -1;15311 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02859 P000.0048;05710 P000.0049;07890 P000.0050;07920 P000.0051;10757 P000.0052;10082 P000.0053;11279 P000.0054;13162 P000.0055;14074 P000.0056;10066 P000.0083;13199 P000.0058;11310 P000.0059;14119 P000.0060;14612 P000.0085;14911 P000.0062;14964 P000.0082;15311 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3177) 16777216, degreeTerms% "02850 1;02853 -1;06596 -1;10238 -1;07920 -1;10757 -1;12612 -1;13647 -1;13162 -1;14074 -1;10631 -1;13672 -1;11310 -1;14119 -1;14729 -1;15149 -1;14964 -1;15311 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02853 P000.0048;06596 P000.0073;07920 P000.0051;10238 P000.0066;10757 P000.0052;12612 P000.0074;13162 P000.0055;13647 P000.0068;14074 P000.0056;10631 P000.0075;11310 P000.0059;13672 P000.0070;14119 P000.0060;14729 P000.0076;14964 P000.0082;15149 P000.0072;15311 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1044809) 67108864, degreeTerms% "02850 1;02852 -1;08821 -1;10459 -1;10082 -1;11279 -1;12612 -1;13647 -1;13162 -1;14074 -1;13507 -1;14707 -1;14612 -1;14911 -1;14729 -1;15149 -1;14964 -1;15311 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02852 P000.0048;08821 P000.0077;10082 P000.0053;10459 P000.0067;11279 P000.0054;12612 P000.0074;13162 P000.0055;13647 P000.0068;14074 P000.0056;13507 P000.0086;14612 P000.0085;14707 P000.0071;14911 P000.0062;14729 P000.0076;14964 P000.0082;15149 P000.0072;15311 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02850 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-11213) 4194304, degreeTerms% "02850 1;02851 -1;08687 -1;12654 -1;10066 -1;13199 -1;10631 -1;13672 -1;11310 -1;14119 -1;13507 -1;14707 -1;14612 -1;14911 -1;14729 -1;15149 -1;14964 -1;15311 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02851 P000.0048;08687 P000.0079;10066 P000.0083;12654 P000.0069;13199 P000.0058;10631 P000.0075;11310 P000.0059;13672 P000.0070;14119 P000.0060;13507 P000.0086;14612 P000.0085;14707 P000.0071;14911 P000.0062;14729 P000.0076;14964 P000.0082;15149 P000.0072;15311 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-346335) 33554432, degreeTerms% "06445 1;06451 -1;16585 -1;17358 -1;18685 -1;19668 -1;18743 -1;19766 -1;23017 -1;23376 -1;22285 -1;24369 -1;25926 -1;26912 -1;26322 -1;27126 -1;30592 -1;31103 -1;25198 -1;25396 -1;28374 -1;29043 -1;28595 -1;29277 -1;31480 -1;31855 -1;32284 -1;32795 -1;33248 -1;33896 -1;33461 -1;33993 -1;34165 -1;34361 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06451 R004.1546;16585 R004.1547;17358 R004.1548;18685 R004.1549;19668 R004.1550;18743 R004.1551;19766 R004.1552;23017 R004.1553;23376 R004.1554;22285 R004.1555;24369 R004.1556;25926 R004.1557;26912 R004.1558;26322 R004.1559;27126 R004.1560;30592 R004.1561;31103 R004.1562;25198 R004.1563;25396 R005.1612;28374 R004.1565;29043 R005.1613;28595 R004.1567;29277 R004.1568;31480 R004.1569;31855 R004.1570;32284 R004.1571;32795 R004.1572;33248 R004.1573;33896 R004.1574;33461 R004.1575;33993 R004.1576;34165 R004.1577;34361 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1537241) 67108864, degreeTerms% "06445 1;06450 -1;16972 -1;17358 -1;19472 -1;19668 -1;19557 -1;19766 -1;23286 -1;23376 -1;24240 -1;24369 -1;26658 -1;26912 -1;27018 -1;27126 -1;31024 -1;31103 -1;24935 -1;25396 -1;27872 -1;29043 -1;29144 -1;29277 -1;31776 -1;31855 -1;32717 -1;32795 -1;33841 -1;33896 -1;33942 -1;33993 -1;34256 -1;34361 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06450 R004.1546;16972 R004.1579;17358 R004.1548;19472 R004.1580;19668 R004.1550;19557 R004.1581;19766 R004.1552;23286 R004.1582;23376 R004.1554;24240 R005.1611;24369 R004.1556;26658 R004.1584;26912 R004.1558;27018 R004.1585;27126 R004.1560;31024 R004.1586;31103 R004.1562;24935 R004.1587;25396 R005.1612;27872 R004.1588;29043 R005.1613;29144 R004.1589;29277 R004.1568;31776 R004.1590;31855 R004.1570;32717 R004.1591;32795 R004.1572;33841 R004.1592;33896 R004.1574;33942 R004.1593;33993 R004.1576;34256 R004.1594;34361 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (142445) 67108864, degreeTerms% "06445 1;06449 -1;18418 -1;18685 -1;19472 -1;19668 -1;22760 -1;23017 -1;23286 -1;23376 -1;25799 -1;25926 -1;26658 -1;26912 -1;30525 -1;30592 -1;31024 -1;31103 -1;27729 -1;28374 -1;27872 -1;29043 -1;31413 -1;31480 -1;31776 -1;31855 -1;33170 -1;33248 -1;33841 -1;33896 -1;34074 -1;34165 -1;34256 -1;34361 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06449 R004.1546;18418 R004.1595;18685 R004.1549;19472 R004.1580;19668 R004.1550;22760 R004.1596;23017 R004.1553;23286 R004.1582;23376 R004.1554;25799 R004.1597;25926 R004.1557;26658 R004.1584;26912 R004.1558;30525 R004.1598;30592 R004.1561;31024 R004.1586;31103 R004.1562;27729 R004.1599;28374 R004.1565;27872 R004.1588;29043 R005.1613;31413 R005.1600;31480 R004.1569;31776 R004.1590;31855 R004.1570;33170 R005.1601;33248 R004.1573;33841 R004.1592;33896 R004.1574;34074 R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-95399) 16777216, degreeTerms% "06445 1;06448 -1;18520 -1;18743 -1;19557 -1;19766 -1;22760 -1;23017 -1;23286 -1;23376 -1;26168 -1;26322 -1;27018 -1;27126 -1;30525 -1;30592 -1;31024 -1;31103 -1;28484 -1;28595 -1;29144 -1;29277 -1;31413 -1;31480 -1;31776 -1;31855 -1;33383 -1;33461 -1;33942 -1;33993 -1;34074 -1;34165 -1;34256 -1;34361 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06448 R004.1546;18520 R005.1603;18743 R004.1551;19557 R004.1581;19766 R004.1552;22760 R004.1596;23017 R004.1553;23286 R004.1582;23376 R004.1554;26168 R005.1604;26322 R004.1559;27018 R004.1585;27126 R004.1560;30525 R004.1598;30592 R004.1561;31024 R004.1586;31103 R004.1562;28484 R005.1605;28595 R004.1567;29144 R004.1589;29277 R004.1568;31413 R005.1600;31480 R004.1569;31776 R004.1590;31855 R004.1570;33383 R005.1606;33461 R004.1575;33942 R004.1593;33993 R004.1576;34074 R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (208299) 67108864, degreeTerms% "06445 1;06447 -1;21870 -1;22285 -1;24240 -1;24369 -1;25799 -1;25926 -1;26658 -1;26912 -1;26168 -1;26322 -1;27018 -1;27126 -1;30525 -1;30592 -1;31024 -1;31103 -1;32218 -1;32284 -1;32717 -1;32795 -1;33170 -1;33248 -1;33841 -1;33896 -1;33383 -1;33461 -1;33942 -1;33993 -1;34074 -1;34165 -1;34256 -1;34361 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06447 R004.1546;21870 R005.1607;22285 R004.1555;24240 R005.1611;24369 R004.1556;25799 R004.1597;25926 R004.1557;26658 R004.1584;26912 R004.1558;26168 R005.1604;26322 R004.1559;27018 R004.1585;27126 R004.1560;30525 R004.1598;30592 R004.1561;31024 R004.1586;31103 R004.1562;32218 R005.1608;32284 R004.1571;32717 R004.1591;32795 R004.1572;33170 R005.1601;33248 R004.1573;33841 R004.1592;33896 R004.1574;33383 R005.1606;33461 R004.1575;33942 R004.1593;33993 R004.1576;34074 R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06445 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-581657) 33554432, degreeTerms% "06445 1;06446 -1;24714 -1;25198 -1;24935 -1;25396 -1;27729 -1;28374 -1;27872 -1;29043 -1;28484 -1;28595 -1;29144 -1;29277 -1;31413 -1;31480 -1;31776 -1;31855 -1;32218 -1;32284 -1;32717 -1;32795 -1;33170 -1;33248 -1;33841 -1;33896 -1;33383 -1;33461 -1;33942 -1;33993 -1;34074 -1;34165 -1;34256 -1;34361 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06446 R004.1546;24714 R005.1609;25198 R004.1563;24935 R004.1587;25396 R005.1612;27729 R004.1599;28374 R004.1565;27872 R004.1588;29043 R005.1613;28484 R005.1605;28595 R004.1567;29144 R004.1589;29277 R004.1568;31413 R005.1600;31480 R004.1569;31776 R004.1590;31855 R004.1570;32218 R005.1608;32284 R004.1571;32717 R004.1591;32795 R004.1572;33170 R005.1601;33248 R004.1573;33841 R004.1592;33896 R004.1574;33383 R005.1606;33461 R004.1575;33942 R004.1593;33993 R004.1576;34074 R005.1602;34165 R004.1577;34256 R004.1594;34361 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-547701) 16777216, degreeTerms% "02913 1;02917 -1;06458 -1;07909 -1;10246 -1;10792 -1;10466 -1;11299 -1;13655 -1;14100 -1;12668 -1;13217 -1;13698 -1;14147 -1;14719 -1;14953 -1;15194 -1;15356 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02917 P000.0048;06458 P000.0065;07909 P000.0050;10246 P000.0087;10792 P000.0052;10466 P000.0067;11299 P000.0054;13655 P000.0088;14100 P000.0056;12668 P000.0069;13217 P000.0058;13698 P000.0070;14147 P000.0060;14719 P000.0090;14953 P000.0062;15194 P000.0072;15356 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4020531) 67108864, degreeTerms% "02913 1;02922 -1;05738 -1;07909 -1;07940 -1;10792 -1;10103 -1;11299 -1;13181 -1;14100 -1;10134 -1;13217 -1;11377 -1;14147 -1;14632 -1;14953 -1;15005 -1;15356 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02922 P000.0048;05738 P000.0049;07909 P000.0050;07940 P000.0051;10792 P000.0052;10103 P000.0053;11299 P000.0054;13181 P000.0055;14100 P000.0056;10134 P000.0057;13217 P000.0058;11377 P000.0059;14147 P000.0060;14632 P000.0061;14953 P000.0062;15005 P000.0063;15356 P000.0064"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-739679) 67108864, degreeTerms% "02913 1;02916 -1;06526 -1;10246 -1;07940 -1;10792 -1;12630 -1;13655 -1;13181 -1;14100 -1;10596 -1;13698 -1;11377 -1;14147 -1;14802 -1;15194 -1;15005 -1;15356 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02916 P000.0048;06526 P000.0073;07940 P000.0051;10246 P000.0087;10792 P000.0052;12630 P000.0095;13181 P000.0055;13655 P000.0088;14100 P000.0056;10596 P000.0075;11377 P000.0059;13698 P000.0070;14147 P000.0060;14802 P000.0096;15005 P000.0063;15194 P000.0072;15356 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-74879) 16777216, degreeTerms% "02913 1;02915 -1;08730 -1;10466 -1;10103 -1;11299 -1;12630 -1;13655 -1;13181 -1;14100 -1;13548 -1;14719 -1;14632 -1;14953 -1;14802 -1;15194 -1;15005 -1;15356 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02915 P000.0048;08730 P000.0077;10103 P000.0053;10466 P000.0067;11299 P000.0054;12630 P000.0095;13181 P000.0055;13655 P000.0088;14100 P000.0056;13548 P000.0078;14632 P000.0061;14719 P000.0090;14953 P000.0062;14802 P000.0096;15005 P000.0063;15194 P000.0072;15356 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02913 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-589081) 67108864, degreeTerms% "02913 1;02914 -1;08862 -1;12668 -1;10134 -1;13217 -1;10596 -1;13698 -1;11377 -1;14147 -1;13548 -1;14719 -1;14632 -1;14953 -1;14802 -1;15194 -1;15005 -1;15356 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02914 P000.0048;08862 P000.0079;10134 P000.0057;12668 P000.0069;13217 P000.0058;10596 P000.0075;11377 P000.0059;13698 P000.0070;14147 P000.0060;13548 P000.0078;14632 P000.0061;14719 P000.0090;14953 P000.0062;14802 P000.0096;15005 P000.0063;15194 P000.0072;15356 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2709783) 67108864, degreeTerms% "06452 1;06458 -1;16586 -1;17359 -1;18686 -1;19670 -1;18744 -1;19767 -1;23018 -1;23378 -1;22289 -1;24371 -1;25929 -1;26915 -1;26325 -1;27129 -1;30596 -1;31107 -1;25200 -1;25397 -1;28377 -1;29045 -1;28598 -1;29280 -1;31484 -1;31859 -1;32285 -1;32796 -1;33249 -1;33897 -1;33462 -1;33994 -1;34166 -1;34362 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06458 R004.1546;16586 R004.1547;17359 R004.1548;18686 R004.1549;19670 R004.1550;18744 R004.1551;19767 R004.1552;23018 R004.1553;23378 R004.1554;22289 R004.1555;24371 R004.1556;25929 R004.1557;26915 R004.1558;26325 R004.1559;27129 R004.1560;30596 R004.1561;31107 R004.1562;25200 R004.1563;25397 R005.1612;28377 R004.1565;29045 R005.1613;28598 R004.1567;29280 R004.1568;31484 R004.1569;31859 R004.1570;32285 R004.1571;32796 R004.1572;33249 R004.1573;33897 R004.1574;33462 R004.1575;33994 R004.1576;34166 R004.1577;34362 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-150283) 33554432, degreeTerms% "06452 1;06457 -1;16977 -1;17359 -1;19473 -1;19670 -1;19558 -1;19767 -1;23287 -1;23378 -1;24242 -1;24371 -1;26661 -1;26915 -1;27020 -1;27129 -1;31028 -1;31107 -1;24939 -1;25397 -1;27877 -1;29045 -1;29147 -1;29280 -1;31780 -1;31859 -1;32718 -1;32796 -1;33842 -1;33897 -1;33943 -1;33994 -1;34257 -1;34362 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06457 R004.1546;16977 R004.1579;17359 R004.1548;19473 R004.1580;19670 R004.1550;19558 R004.1581;19767 R004.1552;23287 R004.1582;23378 R004.1554;24242 R004.1583;24371 R004.1556;26661 R004.1584;26915 R004.1558;27020 R004.1585;27129 R004.1560;31028 R004.1586;31107 R004.1562;24939 R004.1587;25397 R005.1612;27877 R004.1588;29045 R005.1613;29147 R004.1589;29280 R004.1568;31780 R004.1590;31859 R004.1570;32718 R004.1591;32796 R004.1572;33842 R004.1592;33897 R004.1574;33943 R004.1593;33994 R004.1576;34257 R004.1594;34362 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-373761) 33554432, degreeTerms% "06452 1;06456 -1;18415 -1;18686 -1;19473 -1;19670 -1;22761 -1;23018 -1;23287 -1;23378 -1;25798 -1;25929 -1;26661 -1;26915 -1;30529 -1;30596 -1;31028 -1;31107 -1;27734 -1;28377 -1;27877 -1;29045 -1;31417 -1;31484 -1;31780 -1;31859 -1;33171 -1;33249 -1;33842 -1;33897 -1;34075 -1;34166 -1;34257 -1;34362 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06456 R004.1546;18415 R004.1595;18686 R004.1549;19473 R004.1580;19670 R004.1550;22761 R004.1596;23018 R004.1553;23287 R004.1582;23378 R004.1554;25798 R004.1597;25929 R004.1557;26661 R004.1584;26915 R004.1558;30529 R004.1598;30596 R004.1561;31028 R004.1586;31107 R004.1562;27734 R004.1599;28377 R004.1565;27877 R004.1588;29045 R005.1613;31417 R005.1600;31484 R004.1569;31780 R004.1590;31859 R004.1570;33171 R005.1601;33249 R004.1573;33842 R004.1592;33897 R004.1574;34075 R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (66493) 67108864, degreeTerms% "06452 1;06455 -1;18517 -1;18744 -1;19558 -1;19767 -1;22761 -1;23018 -1;23287 -1;23378 -1;26167 -1;26325 -1;27020 -1;27129 -1;30529 -1;30596 -1;31028 -1;31107 -1;28487 -1;28598 -1;29147 -1;29280 -1;31417 -1;31484 -1;31780 -1;31859 -1;33384 -1;33462 -1;33943 -1;33994 -1;34075 -1;34166 -1;34257 -1;34362 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06455 R004.1546;18517 R005.1603;18744 R004.1551;19558 R004.1581;19767 R004.1552;22761 R004.1596;23018 R004.1553;23287 R004.1582;23378 R004.1554;26167 R005.1604;26325 R004.1559;27020 R004.1585;27129 R004.1560;30529 R004.1598;30596 R004.1561;31028 R004.1586;31107 R004.1562;28487 R005.1605;28598 R004.1567;29147 R004.1589;29280 R004.1568;31417 R005.1600;31484 R004.1569;31780 R004.1590;31859 R004.1570;33384 R005.1606;33462 R004.1575;33943 R004.1593;33994 R004.1576;34075 R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (241879) 67108864, degreeTerms% "06452 1;06454 -1;21874 -1;22289 -1;24242 -1;24371 -1;25798 -1;25929 -1;26661 -1;26915 -1;26167 -1;26325 -1;27020 -1;27129 -1;30529 -1;30596 -1;31028 -1;31107 -1;32219 -1;32285 -1;32718 -1;32796 -1;33171 -1;33249 -1;33842 -1;33897 -1;33384 -1;33462 -1;33943 -1;33994 -1;34075 -1;34166 -1;34257 -1;34362 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06454 R004.1546;21874 R005.1607;22289 R004.1555;24242 R004.1583;24371 R004.1556;25798 R004.1597;25929 R004.1557;26661 R004.1584;26915 R004.1558;26167 R005.1604;26325 R004.1559;27020 R004.1585;27129 R004.1560;30529 R004.1598;30596 R004.1561;31028 R004.1586;31107 R004.1562;32219 R005.1608;32285 R004.1571;32718 R004.1591;32796 R004.1572;33171 R005.1601;33249 R004.1573;33842 R004.1592;33897 R004.1574;33384 R005.1606;33462 R004.1575;33943 R004.1593;33994 R004.1576;34075 R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06452 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1099055) 67108864, degreeTerms% "06452 1;06453 -1;24719 -1;25200 -1;24939 -1;25397 -1;27734 -1;28377 -1;27877 -1;29045 -1;28487 -1;28598 -1;29147 -1;29280 -1;31417 -1;31484 -1;31780 -1;31859 -1;32219 -1;32285 -1;32718 -1;32796 -1;33171 -1;33249 -1;33842 -1;33897 -1;33384 -1;33462 -1;33943 -1;33994 -1;34075 -1;34166 -1;34257 -1;34362 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06453 R004.1546;24719 R005.1609;25200 R004.1563;24939 R004.1587;25397 R005.1612;27734 R004.1599;28377 R004.1565;27877 R004.1588;29045 R005.1613;28487 R005.1605;28598 R004.1567;29147 R004.1589;29280 R004.1568;31417 R005.1600;31484 R004.1569;31780 R004.1590;31859 R004.1570;32219 R005.1608;32285 R004.1571;32718 R004.1591;32796 R004.1572;33171 R005.1601;33249 R004.1573;33842 R004.1592;33897 R004.1574;33384 R005.1606;33462 R004.1575;33943 R004.1593;33994 R004.1576;34075 R005.1602;34166 R004.1577;34257 R004.1594;34362 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-162865) 33554432, degreeTerms% "03025 1;03028 -1;06465 -1;08026 -1;10220 -1;10875 -1;10480 -1;11426 -1;13667 -1;14246 -1;12677 -1;13322 -1;13665 -1;14245 -1;14832 -1;15074 -1;15242 -1;15404 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03028 P000.0048;06465 P000.0073;08026 P000.0051;10220 P000.0093;10875 P000.0052;12677 P000.0095;13322 P000.0055;13665 P000.0088;14245 P000.0056;10480 P000.0075;11426 P000.0059;13667 P000.0094;14246 P000.0060;14832 P000.0096;15074 P000.0082;15242 P000.0072;15404 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-538911) 67108864, degreeTerms% "03025 1;03032 -1;05800 -1;08026 -1;08025 -1;10875 -1;10183 -1;11426 -1;13323 -1;14246 -1;10181 -1;13322 -1;11424 -1;14245 -1;14636 -1;15074 -1;15071 -1;15404 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03032 P000.0048;05800 P000.0049;08025 P000.0050;08026 P000.0051;10875 P000.0052;10181 P000.0053;11424 P000.0054;13322 P000.0055;14245 P000.0056;10183 P000.0057;13323 P000.0058;11426 P000.0059;14246 P000.0060;14636 P000.0081;15071 P000.0062;15074 P000.0082;15404 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-725531) 33554432, degreeTerms% "03025 1;03029 -1;06463 -1;10220 -1;08025 -1;10875 -1;12674 -1;13667 -1;13323 -1;14246 -1;10477 -1;13665 -1;11424 -1;14245 -1;14827 -1;15242 -1;15071 -1;15404 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03029 P000.0080;06463 P000.0065;08025 P000.0050;10220 P000.0093;10875 P000.0052;10477 P000.0067;11424 P000.0054;13665 P000.0088;14245 P000.0056;12674 P000.0089;13323 P000.0058;13667 P000.0094;14246 P000.0060;14827 P000.0090;15071 P000.0062;15242 P000.0072;15404 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-353585) 33554432, degreeTerms% "03025 1;03026 -1;08891 -1;10480 -1;10183 -1;11426 -1;12674 -1;13667 -1;13323 -1;14246 -1;13620 -1;14832 -1;14636 -1;15074 -1;14827 -1;15242 -1;15071 -1;15404 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03026 P000.0048;08891 P000.0079;10183 P000.0057;12674 P000.0089;13323 P000.0058;10480 P000.0075;11426 P000.0059;13667 P000.0094;14246 P000.0060;13620 P000.0078;14636 P000.0081;14827 P000.0090;15071 P000.0062;14832 P000.0096;15074 P000.0082;15242 P000.0072;15404 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03025 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-120185) 33554432, degreeTerms% "03025 1;03027 -1;08890 -1;12677 -1;10181 -1;13322 -1;10477 -1;13665 -1;11424 -1;14245 -1;13620 -1;14832 -1;14636 -1;15074 -1;14827 -1;15242 -1;15071 -1;15404 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03027 P000.0048;08890 P000.0077;10181 P000.0053;10477 P000.0067;11424 P000.0054;12677 P000.0095;13322 P000.0055;13665 P000.0088;14245 P000.0056;13620 P000.0078;14636 P000.0081;14827 P000.0090;15071 P000.0062;14832 P000.0096;15074 P000.0082;15242 P000.0072;15404 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-79735) 16777216, degreeTerms% "06459 1;06465 -1;16587 -1;17360 -1;18678 -1;19671 -1;18746 -1;19768 -1;23021 -1;23379 -1;22290 -1;24373 -1;25920 -1;26917 -1;26346 -1;27141 -1;30597 -1;31108 -1;25210 -1;25408 -1;28388 -1;29057 -1;28609 -1;29292 -1;31485 -1;31860 -1;32286 -1;32797 -1;33250 -1;33898 -1;33463 -1;33995 -1;34167 -1;34363 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06465 R004.1546;16587 R004.1547;17360 R004.1548;18678 R005.1614;19671 R004.1550;18746 R004.1551;19768 R004.1552;23021 R004.1553;23379 R004.1554;22290 R004.1555;24373 R004.1556;25920 R005.1615;26917 R004.1558;26346 R004.1559;27141 R004.1560;30597 R004.1561;31108 R004.1562;25210 R004.1563;25408 R004.1564;28388 R004.1565;29057 R004.1566;28609 R004.1567;29292 R004.1568;31485 R004.1569;31860 R004.1570;32286 R004.1571;32797 R004.1572;33250 R004.1573;33898 R004.1574;33463 R004.1575;33995 R004.1576;34167 R004.1577;34363 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-813981) 33554432, degreeTerms% "06459 1;06464 -1;17004 -1;17360 -1;19474 -1;19671 -1;19560 -1;19768 -1;23289 -1;23379 -1;24243 -1;24373 -1;26663 -1;26917 -1;27021 -1;27141 -1;31029 -1;31108 -1;24971 -1;25408 -1;27913 -1;29057 -1;29148 -1;29292 -1;31781 -1;31860 -1;32719 -1;32797 -1;33843 -1;33898 -1;33944 -1;33995 -1;34258 -1;34363 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06464 R004.1546;17004 R004.1579;17360 R004.1548;19474 R004.1580;19671 R004.1550;19560 R004.1581;19768 R004.1552;23289 R004.1582;23379 R004.1554;24243 R004.1583;24373 R004.1556;26663 R004.1584;26917 R004.1558;27021 R005.1610;27141 R004.1560;31029 R004.1586;31108 R004.1562;24971 R004.1587;25408 R004.1564;27913 R004.1588;29057 R004.1566;29148 R004.1589;29292 R004.1568;31781 R004.1590;31860 R004.1570;32719 R004.1591;32797 R004.1572;33843 R004.1592;33898 R004.1574;33944 R004.1593;33995 R004.1576;34258 R004.1594;34363 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-922887) 67108864, degreeTerms% "06459 1;06463 -1;18406 -1;18678 -1;19474 -1;19671 -1;22764 -1;23021 -1;23289 -1;23379 -1;25783 -1;25920 -1;26663 -1;26917 -1;30530 -1;30597 -1;31029 -1;31108 -1;27744 -1;28388 -1;27913 -1;29057 -1;31418 -1;31485 -1;31781 -1;31860 -1;33172 -1;33250 -1;33843 -1;33898 -1;34076 -1;34167 -1;34258 -1;34363 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06463 R004.1546;18406 R004.1595;18678 R005.1614;19474 R004.1580;19671 R004.1550;22764 R004.1596;23021 R004.1553;23289 R004.1582;23379 R004.1554;25783 R004.1597;25920 R005.1615;26663 R004.1584;26917 R004.1558;30530 R004.1598;30597 R004.1561;31029 R004.1586;31108 R004.1562;27744 R004.1599;28388 R004.1565;27913 R004.1588;29057 R004.1566;31418 R005.1600;31485 R004.1569;31781 R004.1590;31860 R004.1570;33172 R005.1601;33250 R004.1573;33843 R004.1592;33898 R004.1574;34076 R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-96387) 16777216, degreeTerms% "06459 1;06462 -1;18521 -1;18746 -1;19560 -1;19768 -1;22764 -1;23021 -1;23289 -1;23379 -1;26180 -1;26346 -1;27021 -1;27141 -1;30530 -1;30597 -1;31029 -1;31108 -1;28488 -1;28609 -1;29148 -1;29292 -1;31418 -1;31485 -1;31781 -1;31860 -1;33385 -1;33463 -1;33944 -1;33995 -1;34076 -1;34167 -1;34258 -1;34363 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06462 R004.1546;18521 R005.1603;18746 R004.1551;19560 R004.1581;19768 R004.1552;22764 R004.1596;23021 R004.1553;23289 R004.1582;23379 R004.1554;26180 R005.1604;26346 R004.1559;27021 R005.1610;27141 R004.1560;30530 R004.1598;30597 R004.1561;31029 R004.1586;31108 R004.1562;28488 R005.1605;28609 R004.1567;29148 R004.1589;29292 R004.1568;31418 R005.1600;31485 R004.1569;31781 R004.1590;31860 R004.1570;33385 R005.1606;33463 R004.1575;33944 R004.1593;33995 R004.1576;34076 R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-447807) 67108864, degreeTerms% "06459 1;06461 -1;21875 -1;22290 -1;24243 -1;24373 -1;25783 -1;25920 -1;26663 -1;26917 -1;26180 -1;26346 -1;27021 -1;27141 -1;30530 -1;30597 -1;31029 -1;31108 -1;32220 -1;32286 -1;32719 -1;32797 -1;33172 -1;33250 -1;33843 -1;33898 -1;33385 -1;33463 -1;33944 -1;33995 -1;34076 -1;34167 -1;34258 -1;34363 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06461 R004.1546;21875 R005.1607;22290 R004.1555;24243 R004.1583;24373 R004.1556;25783 R004.1597;25920 R005.1615;26663 R004.1584;26917 R004.1558;26180 R005.1604;26346 R004.1559;27021 R005.1610;27141 R004.1560;30530 R004.1598;30597 R004.1561;31029 R004.1586;31108 R004.1562;32220 R005.1608;32286 R004.1571;32719 R004.1591;32797 R004.1572;33172 R005.1601;33250 R004.1573;33843 R004.1592;33898 R004.1574;33385 R005.1606;33463 R004.1575;33944 R004.1593;33995 R004.1576;34076 R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06459 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2208871) 67108864, degreeTerms% "06459 1;06460 -1;24746 -1;25210 -1;24971 -1;25408 -1;27744 -1;28388 -1;27913 -1;29057 -1;28488 -1;28609 -1;29148 -1;29292 -1;31418 -1;31485 -1;31781 -1;31860 -1;32220 -1;32286 -1;32719 -1;32797 -1;33172 -1;33250 -1;33843 -1;33898 -1;33385 -1;33463 -1;33944 -1;33995 -1;34076 -1;34167 -1;34258 -1;34363 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06460 R004.1546;24746 R005.1609;25210 R004.1563;24971 R004.1587;25408 R004.1564;27744 R004.1599;28388 R004.1565;27913 R004.1588;29057 R004.1566;28488 R005.1605;28609 R004.1567;29148 R004.1589;29292 R004.1568;31418 R005.1600;31485 R004.1569;31781 R004.1590;31860 R004.1570;32220 R005.1608;32286 R004.1571;32719 R004.1591;32797 R004.1572;33172 R005.1601;33250 R004.1573;33843 R004.1592;33898 R004.1574;33385 R005.1606;33463 R004.1575;33944 R004.1593;33995 R004.1576;34076 R005.1602;34167 R004.1577;34258 R004.1594;34363 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-120429) 16777216, degreeTerms% "03044 1;03048 -1;06472 -1;08033 -1;10232 -1;10889 -1;10494 -1;11439 -1;13681 -1;14259 -1;12606 -1;13335 -1;13705 -1;14272 -1;14793 -1;15081 -1;15248 -1;15410 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03048 P000.0048;06472 P000.0065;08033 P000.0050;10232 P000.0093;10889 P000.0052;10494 P000.0067;11439 P000.0054;13681 P000.0088;14259 P000.0056;12606 P000.0089;13335 P000.0058;13705 P000.0094;14272 P000.0060;14793 P000.0090;15081 P000.0062;15248 P000.0072;15410 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-786027) 33554432, degreeTerms% "03044 1;03053 -1;05807 -1;08033 -1;08038 -1;10889 -1;10190 -1;11439 -1;13329 -1;14259 -1;10194 -1;13335 -1;11444 -1;14272 -1;14642 -1;15081 -1;15097 -1;15410 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03053 P000.0048;05807 P000.0049;08033 P000.0050;08038 P000.0051;10889 P000.0052;10190 P000.0053;11439 P000.0054;13329 P000.0055;14259 P000.0056;10194 P000.0057;13335 P000.0058;11444 P000.0059;14272 P000.0060;14642 P000.0061;15081 P000.0062;15097 P000.0082;15410 P000.0064"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1525847) 67108864, degreeTerms% "03044 1;03047 -1;06505 -1;10232 -1;08038 -1;10889 -1;12706 -1;13681 -1;13329 -1;14259 -1;10519 -1;13705 -1;11444 -1;14272 -1;14845 -1;15248 -1;15097 -1;15410 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03047 P000.0048;06505 P000.0073;08038 P000.0051;10232 P000.0093;10889 P000.0052;12706 P000.0095;13329 P000.0055;13681 P000.0088;14259 P000.0056;10519 P000.0075;11444 P000.0059;13705 P000.0094;14272 P000.0060;14845 P000.0096;15097 P000.0082;15248 P000.0072;15410 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2482619) 67108864, degreeTerms% "03044 1;03046 -1;08898 -1;10494 -1;10190 -1;11439 -1;12706 -1;13681 -1;13329 -1;14259 -1;13561 -1;14793 -1;14642 -1;15081 -1;14845 -1;15248 -1;15097 -1;15410 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03046 P000.0048;08898 P000.0077;10190 P000.0053;10494 P000.0067;11439 P000.0054;12706 P000.0095;13329 P000.0055;13681 P000.0088;14259 P000.0056;13561 P000.0086;14642 P000.0061;14793 P000.0090;15081 P000.0062;14845 P000.0096;15097 P000.0082;15248 P000.0072;15410 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03044 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-564243) 67108864, degreeTerms% "03044 1;03045 -1;08750 -1;12606 -1;10194 -1;13335 -1;10519 -1;13705 -1;11444 -1;14272 -1;13561 -1;14793 -1;14642 -1;15081 -1;14845 -1;15248 -1;15097 -1;15410 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03045 P000.0048;08750 P000.0079;10194 P000.0057;12606 P000.0089;13335 P000.0058;10519 P000.0075;11444 P000.0059;13705 P000.0094;14272 P000.0060;13561 P000.0086;14642 P000.0061;14793 P000.0090;15081 P000.0062;14845 P000.0096;15097 P000.0082;15248 P000.0072;15410 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-58227) 8388608, degreeTerms% "06466 1;06472 -1;16588 -1;17361 -1;18680 -1;19673 -1;18748 -1;19770 -1;23023 -1;23381 -1;22273 -1;24374 -1;25922 -1;26919 -1;26338 -1;27142 -1;30598 -1;31109 -1;25211 -1;25410 -1;28390 -1;29059 -1;28611 -1;29294 -1;31486 -1;31861 -1;32287 -1;32798 -1;33251 -1;33899 -1;33464 -1;33996 -1;34168 -1;34364 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06472 R004.1546;16588 R004.1547;17361 R004.1548;18680 R005.1614;19673 R004.1550;18748 R004.1551;19770 R004.1552;23023 R004.1553;23381 R004.1554;22273 R004.1555;24374 R004.1556;25922 R005.1615;26919 R004.1558;26338 R004.1559;27142 R004.1560;30598 R004.1561;31109 R004.1562;25211 R004.1563;25410 R004.1564;28390 R004.1565;29059 R004.1566;28611 R004.1567;29294 R004.1568;31486 R005.1616;31861 R005.1617;32287 R004.1571;32798 R004.1572;33251 R004.1573;33899 R004.1574;33464 R004.1575;33996 R004.1576;34168 R004.1577;34364 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-143353) 4194304, degreeTerms% "06466 1;06471 -1;17005 -1;17361 -1;19475 -1;19673 -1;19561 -1;19770 -1;23290 -1;23381 -1;24244 -1;24374 -1;26664 -1;26919 -1;27022 -1;27142 -1;31030 -1;31109 -1;24973 -1;25410 -1;27915 -1;29059 -1;29150 -1;29294 -1;31783 -1;31861 -1;32720 -1;32798 -1;33844 -1;33899 -1;33945 -1;33996 -1;34259 -1;34364 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06471 R004.1546;17005 R004.1579;17361 R004.1548;19475 R004.1580;19673 R004.1550;19561 R004.1581;19770 R004.1552;23290 R004.1582;23381 R004.1554;24244 R004.1583;24374 R004.1556;26664 R004.1584;26919 R004.1558;27022 R004.1585;27142 R004.1560;31030 R004.1586;31109 R004.1562;24973 R004.1587;25410 R004.1564;27915 R004.1588;29059 R004.1566;29150 R004.1589;29294 R004.1568;31783 R004.1590;31861 R005.1617;32720 R004.1591;32798 R004.1572;33844 R004.1592;33899 R004.1574;33945 R004.1593;33996 R004.1576;34259 R004.1594;34364 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1281101) 67108864, degreeTerms% "06466 1;06470 -1;18408 -1;18680 -1;19475 -1;19673 -1;22765 -1;23023 -1;23290 -1;23381 -1;25785 -1;25922 -1;26664 -1;26919 -1;30531 -1;30598 -1;31030 -1;31109 -1;27746 -1;28390 -1;27915 -1;29059 -1;31420 -1;31486 -1;31783 -1;31861 -1;33173 -1;33251 -1;33844 -1;33899 -1;34077 -1;34168 -1;34259 -1;34364 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06470 R004.1546;18408 R004.1595;18680 R005.1614;19475 R004.1580;19673 R004.1550;22765 R004.1596;23023 R004.1553;23290 R004.1582;23381 R004.1554;25785 R004.1597;25922 R005.1615;26664 R004.1584;26919 R004.1558;30531 R004.1598;30598 R004.1561;31030 R004.1586;31109 R004.1562;27746 R004.1599;28390 R004.1565;27915 R004.1588;29059 R004.1566;31420 R005.1600;31486 R005.1616;31783 R004.1590;31861 R005.1617;33173 R005.1601;33251 R004.1573;33844 R004.1592;33899 R004.1574;34077 R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (147711) 33554432, degreeTerms% "06466 1;06469 -1;18522 -1;18748 -1;19561 -1;19770 -1;22765 -1;23023 -1;23290 -1;23381 -1;26172 -1;26338 -1;27022 -1;27142 -1;30531 -1;30598 -1;31030 -1;31109 -1;28490 -1;28611 -1;29150 -1;29294 -1;31420 -1;31486 -1;31783 -1;31861 -1;33386 -1;33464 -1;33945 -1;33996 -1;34077 -1;34168 -1;34259 -1;34364 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06469 R004.1546;18522 R005.1603;18748 R004.1551;19561 R004.1581;19770 R004.1552;22765 R004.1596;23023 R004.1553;23290 R004.1582;23381 R004.1554;26172 R005.1604;26338 R004.1559;27022 R004.1585;27142 R004.1560;30531 R004.1598;30598 R004.1561;31030 R004.1586;31109 R004.1562;28490 R005.1605;28611 R004.1567;29150 R004.1589;29294 R004.1568;31420 R005.1600;31486 R005.1616;31783 R004.1590;31861 R005.1617;33386 R005.1606;33464 R004.1575;33945 R004.1593;33996 R004.1576;34077 R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-118629) 8388608, degreeTerms% "06466 1;06468 -1;21860 -1;22273 -1;24244 -1;24374 -1;25785 -1;25922 -1;26664 -1;26919 -1;26172 -1;26338 -1;27022 -1;27142 -1;30531 -1;30598 -1;31030 -1;31109 -1;32221 -1;32287 -1;32720 -1;32798 -1;33173 -1;33251 -1;33844 -1;33899 -1;33386 -1;33464 -1;33945 -1;33996 -1;34077 -1;34168 -1;34259 -1;34364 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06468 R004.1546;21860 R005.1607;22273 R004.1555;24244 R004.1583;24374 R004.1556;25785 R004.1597;25922 R005.1615;26664 R004.1584;26919 R004.1558;26172 R005.1604;26338 R004.1559;27022 R004.1585;27142 R004.1560;30531 R004.1598;30598 R004.1561;31030 R004.1586;31109 R004.1562;32221 R005.1608;32287 R004.1571;32720 R004.1591;32798 R004.1572;33173 R005.1601;33251 R004.1573;33844 R004.1592;33899 R004.1574;33386 R005.1606;33464 R004.1575;33945 R004.1593;33996 R004.1576;34077 R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows07408
end
end
