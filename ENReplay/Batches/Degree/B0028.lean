module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P029
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayMin.Minimum2
public import ENReplay.Keys.P000
public import ENReplay.DegreeTransfer.P002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019

@[expose] public section

/- ENReplay.Batches.Degree.B0028 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows01792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-375307) 16777216, degreeTerms% "00756 1;00757 -1;04699 -1;04993 -1;04755 -1;05218 -1;07014 -1;07410 -1;07132 -1;07500 -1;05412 -1;06211 -1;05542 -1;06463 -1;07566 -1;07825 -1;07650 -1;08025 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00757 P001.0484;04699 P001.0522;04755 P001.0486;04993 P001.0487;05218 P001.0488;05412 P004.1302;05542 P001.0490;06211 P001.0491;06463 P001.0492;07014 P001.0493;07132 P001.0494;07410 P001.0495;07500 P001.0496;07566 P001.0497;07650 P001.0498;07825 P001.0499;08025 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1069435) 67108864, degreeTerms% "00756 1;00758 -1;03900 -1;04495 -1;04071 -1;04564 -1;05412 -2;06211 -2;05542 -2;06463 -2;07566 -1;07825 -1;07650 -1;08025 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00758 P001.0452;03900 P001.0513;04071 P001.0503;04495 P001.0510;04564 P001.0504;05412 P004.1302;05542 P001.0490;06211 P001.0491;06463 P001.0492;05412 P004.1303;05542 P001.0507;06211 P001.0512;06463 P001.0508;07566 P001.0497;07650 P001.0498;07825 P001.0499;08025 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1413806735556894457820441489768823971) 48576533260022579878717058408018608128, degreeTerms% "03873 1;03875 -1;15956 -1;16022 -1;16260 -2;16437 -4;17667 -1;17751 -2;16398 -2;18019 -4;18406 -4;18993 -2;19474 -4;17732 -1;19435 -2;19971 -1;19993 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03875 P004.1457;15956 P004.1458;16022 P004.1459;16260 P004.1460;16437 P004.1461;16260 P004.1462;16437 P004.1463;17667 P004.1464;17751 P004.1465;16398 P004.1466;16437 P004.1467;18019 P004.1468;18406 P004.1469;18019 P004.1470;18406 P004.1471;18993 P004.1472;19474 P004.1473;16398 P004.1474;16437 P004.1475;18019 P004.1476;18406 P004.1477;18019 P004.1478;18406 P004.1479;18993 P004.1480;19474 P004.1481;17732 P004.1482;17751 P004.1483;19435 P004.1484;19474 P004.1485;19435 P004.1486;19474 P004.1487;19971 P004.1488;19993 P004.1489"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-976591) 33554432, degreeTerms% "03873 1;03875 -1;15956 -1;16022 -1;16398 -2;16437 -4;17732 -1;17751 -2;16260 -2;18019 -4;18406 -4;19435 -2;19474 -4;17667 -1;18993 -2;19971 -1;19993 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03875 P004.1457;15956 P004.1458;16022 P004.1459;16260 P004.1460;16437 P004.1461;16260 P004.1462;16437 P004.1463;17667 P004.1464;17751 P004.1465;16398 P004.1466;16437 P004.1467;18019 P004.1468;18406 P004.1469;18019 P004.1470;18406 P004.1471;18993 P004.1472;19474 P004.1473;16398 P004.1474;16437 P004.1475;18019 P004.1476;18406 P004.1477;18019 P004.1478;18406 P004.1479;18993 P004.1480;19474 P004.1481;17732 P004.1482;17751 P004.1483;19435 P004.1484;19474 P004.1485;19435 P004.1486;19474 P004.1487;19971 P004.1488;19993 P004.1489"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (75551567364566981953577428364374981) 12144133315005644969679264602004652032, degreeTerms% "03873 1;03874 -1;16214 -1;16260 -1;16398 -1;16437 -1;17653 -1;17667 -1;17732 -1;17751 -1;17975 -2;18019 -4;18406 -2;18962 -3;18993 -3;19435 -3;19474 -3;19947 -1;19971 -2;19993 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03874 P004.1490;16214 P004.1491;16260 P004.1460;16398 P004.1492;16437 P004.1461;17653 P004.1493;17667 P004.1464;17732 P004.1494;17751 P004.1465;17975 P004.1495;18019 P004.1468;18019 P004.1496;18406 P004.1469;18962 P004.1497;18993 P004.1472;19435 P004.1498;19474 P004.1473;17975 P004.1499;18019 P004.1476;18019 P004.1500;18406 P004.1477;18962 P004.1501;18993 P004.1480;19435 P004.1502;19474 P004.1481;18962 P004.1503;19435 P004.1484;18993 P004.1504;19474 P004.1485;19947 P004.1505;19971 P004.1488;19971 P004.1506;19993 P004.1489"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (417497) 67108864, degreeTerms% "03873 1;03874 -1;16214 -1;16260 -1;16398 -1;16437 -1;17653 -1;17667 -1;17732 -1;17751 -1;17975 -2;18019 -4;18406 -2;18962 -3;18993 -3;19435 -3;19474 -3;19947 -1;19971 -2;19993 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (417497) 67108864, degreeTerms% "03873 1;03874 -1;16214 -1;16398 -1;16260 -1;16437 -1;17975 -2;18019 -4;18406 -2;18962 -3;18993 -3;19435 -3;19474 -3;17653 -1;17732 -1;17667 -1;17751 -1;19947 -1;19971 -2;19993 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03874 P004.1490;16214 P004.1491;16260 P004.1460;16398 P004.1492;16437 P004.1461;17653 P004.1493;17667 P004.1464;17732 P004.1494;17751 P004.1465;17975 P004.1495;18019 P004.1468;18019 P004.1496;18406 P004.1469;18962 P004.1497;18993 P004.1472;19435 P004.1498;19474 P004.1473;17975 P004.1499;18019 P004.1476;18019 P004.1500;18406 P004.1477;18962 P004.1501;18993 P004.1480;19435 P004.1502;19474 P004.1481;18962 P004.1503;19435 P004.1484;18993 P004.1504;19474 P004.1485;19947 P004.1505;19971 P004.1488;19971 P004.1506;19993 P004.1489"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (417497) 67108864, degreeTerms% "03873 1;03874 -1;16214 -1;16398 -1;16260 -1;16437 -1;17975 -2;18019 -4;18406 -2;18962 -3;18993 -3;19435 -3;19474 -3;17653 -1;17732 -1;17667 -1;17751 -1;19947 -1;19971 -2;19993 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00058 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (517033) 16777216, degreeTerms% "00058 1;00064 -1;00155 -1;00357 -1;00350 -1;00625 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00064 P001.0442;00155 P001.0448;00350 P001.0445;00357 P001.0449;00625 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00058 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1703501) 33554432, degreeTerms% "00058 1;00059 -1;00209 -1;00357 -1;00504 -1;00625 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00059 P001.0442;00209 P001.0450;00357 P001.0449;00504 P001.0446;00625 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00058 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5345857) 67108864, degreeTerms% "00058 1;00061 -1;00202 -1;00350 -1;00504 -1;00625 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00061 P001.0442;00202 P001.0444;00350 P001.0445;00504 P001.0446;00625 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2341749) 33554432, degreeTerms% "00206 1;00213 -1;00784 -1;01160 -1;01327 -1;02084 -1;01883 -1;02126 -1;02658 -1;03047 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00213 P001.0464;00784 P001.0452;01160 P001.0453;01327 P001.0454;02084 P001.0455;01883 P001.0456;02126 P001.0457;02658 P001.0458;03047 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-10572087) 67108864, degreeTerms% "00206 1;00209 -1;00800 -1;01160 -1;01862 -1;02084 -1;01348 -1;02126 -1;02713 -1;03047 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00209 P001.0464;00800 P001.0465;01160 P001.0453;01862 P001.0461;02084 P001.0455;01348 P001.0466;02126 P001.0457;02713 P001.0463;03047 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1167515) 67108864, degreeTerms% "00206 1;00208 -1;01036 -1;01327 -1;01862 -1;02084 -1;02536 -1;02658 -1;02713 -1;03047 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00208 P001.0464;01036 P001.0460;01327 P001.0454;01862 P001.0461;02084 P001.0455;02536 P001.0467;02658 P001.0458;02713 P001.0463;03047 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-179447) 33554432, degreeTerms% "00206 1;00207 -1;01049 -1;01883 -1;01348 -1;02126 -1;02536 -1;02658 -1;02713 -1;03047 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00207 P001.0464;01049 P001.0474;01883 P001.0456;01348 P001.0466;02126 P001.0457;02536 P001.0467;02658 P001.0458;02713 P001.0463;03047 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-180127) 33554432, degreeTerms% "00793 1;00796 -1;03881 -1;03996 -1;05007 -2;05253 -2;07435 -1;07525 -1;04507 -1;04588 -1;06253 -2;06505 -2;07838 -1;08038 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00796 P001.0452;03881 P001.0519;03996 P001.0502;04507 P001.0510;04588 P001.0504;05007 P001.0520;05253 P001.0488;06253 P001.0491;06505 P001.0492;05007 P001.0521;05253 P001.0506;06253 P001.0512;06505 P001.0508;07435 P001.0495;07525 P001.0496;07838 P001.0499;08038 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1190373) 67108864, degreeTerms% "00793 1;00800 -1;03809 -1;03996 -1;04774 -2;05253 -2;07152 -1;07525 -1;04089 -1;04588 -1;05577 -2;06505 -2;07674 -1;08038 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00800 P001.0452;03809 P001.0501;03996 P001.0502;04089 P001.0503;04588 P001.0504;04774 P001.0486;05253 P001.0488;05577 P001.0490;06505 P001.0492;04774 P001.0505;05253 P001.0506;05577 P001.0507;06505 P001.0508;07152 P001.0494;07525 P001.0496;07674 P001.0498;08038 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1540641) 33554432, degreeTerms% "00793 1;00794 -1;04718 -1;05007 -1;04774 -1;05253 -1;07034 -1;07435 -1;07152 -1;07525 -1;05445 -1;06253 -1;05577 -1;06505 -1;07590 -1;07838 -1;07674 -1;08038 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00794 P001.0484;04718 P001.0522;04774 P001.0486;05007 P001.0520;05253 P001.0488;05445 P004.1302;05577 P001.0490;06253 P001.0491;06505 P001.0492;07034 P001.0493;07152 P001.0494;07435 P001.0495;07525 P001.0496;07590 P001.0497;07674 P001.0498;07838 P001.0499;08038 P001.0500"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1540641) 33554432, degreeTerms% "00793 1;00794 -1;04718 -1;05007 -1;04774 -1;05253 -1;07034 -1;07435 -1;07152 -1;07525 -1;05445 -1;06253 -1;05577 -1;06505 -1;07590 -1;07838 -1;07674 -1;08038 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1030009) 67108864, degreeTerms% "00793 1;00795 -1;03913 -1;04507 -1;04089 -1;04588 -1;05445 -2;06253 -2;05577 -2;06505 -2;07590 -1;07838 -1;07674 -1;08038 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00795 P001.0452;03913 P001.0513;04089 P001.0503;04507 P001.0510;04588 P001.0504;05445 P004.1302;05577 P001.0490;06253 P001.0491;06505 P001.0492;05445 P004.1303;05577 P001.0507;06253 P001.0512;06505 P001.0508;07590 P001.0497;07674 P001.0498;07838 P001.0499;08038 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1889791) 67108864, degreeTerms% "00144 1;00155 -1;00743 -1;00918 -1;00909 -1;01546 -1;00959 -1;01566 -1;01559 -1;01796 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00155 P001.0448;00743 P003.1205;00909 P001.0585;00918 P001.0586;01546 P001.0587;00959 P003.1206;01559 P001.0589;01566 P001.0590;01796 P001.0591"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (106235) 16777216, degreeTerms% "00144 1;00146 -1;00779 -1;00918 -1;01298 -1;01546 -1;01318 -1;01566 -1;01715 -1;01796 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00146 P001.0448;00779 P001.0598;00918 P001.0586;01298 P001.0597;01546 P001.0587;01318 P001.0594;01566 P001.0590;01715 P001.0595;01796 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1543727) 67108864, degreeTerms% "00144 1;00149 -1;00770 -1;00909 -1;01298 -1;01546 -1;01311 -1;01559 -1;01715 -1;01796 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00149 P001.0448;00770 P001.0596;00909 P001.0585;01298 P001.0597;01546 P001.0587;01311 P001.0593;01559 P001.0589;01715 P001.0595;01796 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-12607) 33554432, degreeTerms% "00144 1;00145 -1;00825 -1;00959 -1;01318 -1;01566 -1;01311 -1;01559 -1;01715 -1;01796 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00145 P001.0448;00825 P001.0592;00959 P003.1206;01311 P001.0593;01559 P001.0589;01318 P001.0594;01566 P001.0590;01715 P001.0595;01796 P001.0591"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4198549) 67108864, degreeTerms% "00775 1;00784 -1;03804 -1;03984 -1;04083 -1;04576 -1;04762 -1;05232 -1;05549 -1;06470 -1;04768 -1;05239 -1;05556 -1;06477 -1;07139 -1;07507 -1;07657 -1;08032 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00784 P001.0452;03804 P001.0501;03984 P001.0502;04083 P001.0503;04576 P001.0504;04762 P001.0486;05232 P001.0488;05549 P001.0490;06470 P001.0492;04768 P001.0505;05239 P001.0506;05556 P001.0507;06477 P001.0508;07139 P001.0494;07507 P001.0496;07657 P001.0498;08032 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (495015) 16777216, degreeTerms% "00775 1;00779 -1;03880 -1;03984 -1;04501 -1;04576 -1;04999 -1;05232 -1;06218 -1;06470 -1;05006 -1;05239 -1;06225 -1;06477 -1;07417 -1;07507 -1;07832 -1;08032 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00779 P001.0452;03880 P001.0509;03984 P001.0502;04501 P001.0510;04576 P001.0504;04999 P001.0487;05232 P001.0488;06218 P001.0491;06470 P001.0492;05006 P001.0511;05239 P001.0506;06225 P001.0512;06477 P001.0508;07417 P001.0495;07507 P001.0496;07832 P001.0499;08032 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-90711) 4194304, degreeTerms% "00775 1;00778 -1;03907 -1;04083 -1;04501 -1;04576 -1;05418 -1;05549 -1;06218 -1;06470 -1;05424 -1;05556 -1;06225 -1;06477 -1;07573 -1;07657 -1;07832 -1;08032 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00778 P001.0452;03907 P001.0513;04083 P001.0503;04501 P001.0510;04576 P001.0504;05418 P001.0489;05549 P001.0490;06218 P001.0491;06470 P001.0492;05424 P004.1303;05556 P001.0507;06225 P001.0512;06477 P001.0508;07573 P001.0497;07657 P001.0498;07832 P001.0499;08032 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1454663) 67108864, degreeTerms% "00775 1;00777 -1;04704 -1;04762 -1;04999 -1;05232 -1;05418 -1;05549 -1;06218 -1;06470 -1;07021 -1;07139 -1;07417 -1;07507 -1;07573 -1;07657 -1;07832 -1;08032 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00777 P001.0452;04704 P001.0485;04762 P001.0486;04999 P001.0487;05232 P001.0488;05418 P001.0489;05549 P001.0490;06218 P001.0491;06470 P001.0492;07021 P001.0493;07139 P001.0494;07417 P001.0495;07507 P001.0496;07573 P001.0497;07657 P001.0498;07832 P001.0499;08032 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3685) 8388608, degreeTerms% "00775 1;00776 -1;04711 -1;04768 -1;05006 -1;05239 -1;05424 -1;05556 -1;06225 -1;06477 -1;07021 -1;07139 -1;07417 -1;07507 -1;07573 -1;07657 -1;07832 -1;08032 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00776 P001.0452;04711 P001.0515;04768 P001.0505;05006 P001.0511;05239 P001.0506;05424 P004.1303;05556 P001.0507;06225 P001.0512;06477 P001.0508;07021 P001.0493;07139 P001.0494;07417 P001.0495;07507 P001.0496;07573 P001.0497;07657 P001.0498;07832 P001.0499;08032 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-44524954436271321188552799476542403) 866023395859119936679305722223132672, degreeTerms% "03876 1;03881 -1;15957 -1;16024 -1;16262 -2;16439 -2;17669 -1;17753 -1;16400 -1;16441 -1;18021 -2;18408 -2;18994 -1;19475 -1;16401 -1;16442 -1;18022 -2;18409 -2;18995 -1;19476 -1;17735 -1;17755 -1;19441 -2;19480 -2;19972 -1;19994 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03881 P004.1507;15957 P004.1458;16024 P004.1459;16262 P004.1460;16439 P004.1461;16262 P004.1462;16439 P004.1463;17669 P004.1464;17753 P004.1465;16400 P004.1466;16441 P004.1467;18021 P004.1468;18408 P004.1469;18021 P004.1470;18408 P004.1471;18994 P004.1472;19475 P004.1473;16401 P004.1474;16442 P004.1475;18022 P004.1476;18409 P004.1477;18022 P004.1478;18409 P004.1479;18995 P004.1480;19476 P004.1481;17735 P004.1482;17755 P004.1483;19441 P004.1484;19480 P004.1485;19441 P004.1486;19480 P004.1487;19972 P004.1488;19994 P004.1489"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1376735) 67108864, degreeTerms% "03876 1;03880 -1;15958 -1;16024 -1;16399 -2;16439 -2;17733 -1;17753 -1;16263 -1;16441 -1;18023 -2;18408 -2;19436 -1;19475 -1;16264 -1;16442 -1;18024 -2;18409 -2;19437 -1;19476 -1;17670 -1;17755 -1;18998 -2;19480 -2;19973 -1;19994 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03880 P004.1507;15958 P004.1508;16024 P004.1459;16399 P004.1492;16439 P004.1461;16399 P004.1509;16439 P004.1463;17733 P004.1494;17753 P004.1465;16263 P004.1510;16441 P004.1467;18023 P004.1496;18408 P004.1469;18023 P004.1511;18408 P004.1471;19436 P004.1498;19475 P004.1473;16264 P004.1512;16442 P004.1475;18024 P004.1500;18409 P004.1477;18024 P004.1513;18409 P004.1479;19437 P004.1502;19476 P004.1481;17670 P004.1514;17755 P004.1483;18998 P004.1504;19480 P004.1485;18998 P004.1515;19480 P004.1487;19973 P004.1506;19994 P004.1489"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_121_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (39551888218947687735708502026896051) 866023395859119936679305722223132672, degreeTerms% "03876 1;03879 -1;16215 -1;16262 -1;16399 -1;16439 -1;17654 -1;17669 -1;17733 -1;17753 -1;17976 -1;18021 -1;18023 -1;18408 -1;18963 -1;18994 -1;19436 -1;19475 -1;17977 -1;18022 -1;18024 -1;18409 -1;18964 -1;18995 -1;19437 -1;19476 -1;18967 -1;19441 -1;18998 -1;19480 -1;19948 -1;19972 -1;19973 -1;19994 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03879 P004.1516;16215 P004.1491;16262 P004.1460;16399 P004.1492;16439 P004.1461;17654 P004.1493;17669 P004.1464;17733 P004.1494;17753 P004.1465;17976 P004.1495;18021 P004.1468;18023 P004.1496;18408 P004.1469;18963 P004.1497;18994 P004.1472;19436 P004.1498;19475 P004.1473;17977 P004.1499;18022 P004.1476;18024 P004.1500;18409 P004.1477;18964 P004.1501;18995 P004.1480;19437 P004.1502;19476 P004.1481;18967 P004.1503;19441 P004.1484;18998 P004.1504;19480 P004.1485;19948 P004.1505;19972 P004.1488;19973 P004.1506;19994 P004.1489"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3064909) 67108864, degreeTerms% "03876 1;03879 -1;16215 -1;16262 -1;16399 -1;16439 -1;17654 -1;17669 -1;17733 -1;17753 -1;17976 -1;18021 -1;18023 -1;18408 -1;18963 -1;18994 -1;19436 -1;19475 -1;17977 -1;18022 -1;18024 -1;18409 -1;18964 -1;18995 -1;19437 -1;19476 -1;18967 -1;19441 -1;18998 -1;19480 -1;19948 -1;19972 -1;19973 -1;19994 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03879 P004.1516;16215 P004.1491;16262 P004.1460;16399 P004.1492;16439 P004.1461;17654 P004.1493;17669 P004.1464;17733 P004.1494;17753 P004.1465;17976 P004.1495;18021 P004.1468;18023 P004.1496;18408 P004.1469;18963 P004.1497;18994 P004.1472;19436 P004.1498;19475 P004.1473;17977 P004.1499;18022 P004.1476;18024 P004.1500;18409 P004.1477;18964 P004.1501;18995 P004.1480;19437 P004.1502;19476 P004.1481;18967 P004.1503;19441 P004.1484;18998 P004.1504;19480 P004.1485;19948 P004.1505;19972 P004.1488;19973 P004.1506;19994 P004.1489"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-81330625921448175152122562275757281) 13856374333745918986868891555570122752, degreeTerms% "03876 1;03878 -1;16216 -1;16400 -1;16263 -1;16441 -1;17976 -2;18021 -2;18023 -2;18408 -2;18963 -1;18994 -1;19436 -1;19475 -1;17655 -1;17735 -1;17670 -1;17755 -1;18967 -2;19441 -2;18998 -2;19480 -2;19948 -1;19972 -1;19973 -1;19994 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03878 P004.1507;16216 P004.1517;16400 P004.1466;16263 P004.1510;16441 P004.1467;17976 P004.1495;18021 P004.1468;18023 P004.1496;18408 P004.1469;17976 P004.1518;18021 P004.1470;18023 P004.1511;18408 P004.1471;18963 P004.1497;18994 P004.1472;19436 P004.1498;19475 P004.1473;17655 P004.1519;17735 P004.1482;17670 P004.1514;17755 P004.1483;18967 P004.1503;19441 P004.1484;18998 P004.1504;19480 P004.1485;18967 P004.1520;19441 P004.1486;18998 P004.1515;19480 P004.1487;19948 P004.1505;19972 P004.1488;19973 P004.1506;19994 P004.1489"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_121_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1318555) 67108864, degreeTerms% "03876 1;03877 -1;16217 -1;16401 -1;16264 -1;16442 -1;17977 -2;18022 -2;18024 -2;18409 -2;18964 -1;18995 -1;19437 -1;19476 -1;17655 -1;17735 -1;17670 -1;17755 -1;18967 -2;19441 -2;18998 -2;19480 -2;19948 -1;19972 -1;19973 -1;19994 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03877 P004.1507;16217 P004.1521;16401 P004.1474;16264 P004.1512;16442 P004.1475;17977 P004.1499;18022 P004.1476;18024 P004.1500;18409 P004.1477;17977 P004.1522;18022 P004.1478;18024 P004.1513;18409 P004.1479;18964 P004.1501;18995 P004.1480;19437 P004.1502;19476 P004.1481;17655 P004.1519;17735 P004.1482;17670 P004.1514;17755 P004.1483;18967 P004.1503;19441 P004.1484;18998 P004.1504;19480 P004.1485;18967 P004.1520;19441 P004.1486;18998 P004.1515;19480 P004.1487;19948 P004.1505;19972 P004.1488;19973 P004.1506;19994 P004.1489"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_121_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1387853) 8388608, degreeTerms% "00002 1;00003 -1;00037 -1;00078 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00003 P001.0469;00037 P001.0470;00078 P001.0443"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3070777) 33554432, degreeTerms% "00002 1;00007 -1;00021 -1;00078 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00007 P001.0469;00021 P001.0442;00078 P001.0443"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00029 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-151243) 8388608, degreeTerms% "00029 1;00039 -1;00128 -1;00416 -1;00291 -1;00597 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00039 P001.0442;00128 P001.0471;00291 P001.0445;00416 P001.0472;00597 P001.0447"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00029 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-81959) 67108864, degreeTerms% "00029 1;00030 -1;00244 -1;00416 -1;00485 -1;00597 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00030 P001.0442;00244 P001.0450;00416 P001.0472;00485 P001.0582;00597 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00029 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2697) 67108864, degreeTerms% "00029 1;00033 -1;00172 -1;00291 -1;00485 -1;00597 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00033 P001.0442;00172 P001.0583;00291 P001.0445;00485 P001.0582;00597 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (260321) 16777216, degreeTerms% "00241 1;00248 -1;00821 -1;01257 -1;01385 -1;02163 -1;01973 -1;02258 -1;02734 -1;03068 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00248 P001.0464;00821 P001.0452;01257 P001.0453;01385 P001.0518;02163 P001.0516;01973 P001.0456;02258 P001.0457;02734 P001.0458;03068 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-342467) 33554432, degreeTerms% "00241 1;00244 -1;00874 -1;01257 -1;01915 -1;02163 -1;01427 -1;02258 -1;02782 -1;03068 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00244 P001.0464;00874 P001.0465;01257 P001.0453;01915 P001.0461;02163 P001.0516;01427 P001.0466;02258 P001.0457;02782 P001.0517;03068 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-725839) 8388608, degreeTerms% "00241 1;00243 -1;01091 -1;01385 -1;01915 -1;02163 -1;02520 -1;02734 -1;02782 -1;03068 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00243 P001.0464;01091 P001.0460;01385 P001.0518;01915 P001.0461;02163 P001.0516;02520 P001.0473;02734 P001.0458;02782 P001.0517;03068 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1414907) 16777216, degreeTerms% "00241 1;00242 -1;01010 -1;01973 -1;01427 -1;02258 -1;02520 -1;02734 -1;02782 -1;03068 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00242 P001.0464;01010 P001.0474;01973 P001.0456;01427 P001.0466;02258 P001.0457;02520 P001.0473;02734 P001.0458;02782 P001.0517;03068 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-683649) 33554432, degreeTerms% "00867 1;00870 -1;03887 -1;04066 -1;05050 -2;05393 -2;07472 -1;07562 -1;04542 -1;04635 -1;06400 -2;06652 -2;07864 -1;08064 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00870 P001.0452;03887 P001.0519;04066 P001.0502;04542 P001.0510;04635 P001.0504;05050 P001.0520;05393 P001.0488;06400 P001.0491;06652 P001.0492;05050 P001.0521;05393 P001.0506;06400 P001.0512;06652 P001.0508;07472 P001.0495;07562 P001.0496;07864 P001.0499;08064 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1983607) 33554432, degreeTerms% "00867 1;00874 -1;03832 -1;04066 -1;04838 -2;05393 -2;07212 -1;07562 -1;04119 -1;04635 -1;05682 -2;06652 -2;07709 -1;08064 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00874 P001.0452;03832 P001.0501;04066 P001.0502;04119 P001.0503;04635 P001.0504;04838 P001.0486;05393 P001.0488;05682 P001.0490;06652 P001.0492;04838 P001.0505;05393 P001.0506;05682 P001.0507;06652 P001.0508;07212 P001.0494;07562 P001.0496;07709 P001.0498;08064 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (364479) 33554432, degreeTerms% "00867 1;00868 -1;04744 -1;05050 -1;04838 -1;05393 -1;07094 -1;07472 -1;07212 -1;07562 -1;05480 -1;06400 -1;05682 -1;06652 -1;07625 -1;07864 -1;07709 -1;08064 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00868 P001.0484;04744 P001.0522;04838 P001.0486;05050 P001.0520;05393 P001.0488;05480 P001.0489;05682 P001.0490;06400 P001.0491;06652 P001.0492;07094 P001.0493;07212 P001.0494;07472 P001.0495;07562 P001.0496;07625 P001.0497;07709 P001.0498;07864 P001.0499;08064 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (364479) 33554432, degreeTerms% "00867 1;00868 -1;04744 -1;05050 -1;04838 -1;05393 -1;07094 -1;07472 -1;07212 -1;07562 -1;05480 -1;06400 -1;05682 -1;06652 -1;07625 -1;07864 -1;07709 -1;08064 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows01824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1155601) 67108864, degreeTerms% "00867 1;00869 -1;03952 -1;04542 -1;04119 -1;04635 -1;05480 -2;06400 -2;05682 -2;06652 -2;07625 -1;07864 -1;07709 -1;08064 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00869 P001.0452;03952 P001.0513;04119 P001.0503;04542 P001.0510;04635 P001.0504;05480 P001.0489;05682 P001.0490;06400 P001.0491;06652 P001.0492;05480 P001.0514;05682 P001.0507;06400 P001.0512;06652 P001.0508;07625 P001.0497;07709 P001.0498;07864 P001.0499;08064 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2216971) 33554432, degreeTerms% "00027 1;00037 -1;00126 -1;00289 -1;00411 -1;00595 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00037 P001.0442;00126 P001.0448;00289 P001.0445;00411 P001.0449;00595 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2741103) 67108864, degreeTerms% "00027 1;00031 -1;00167 -1;00289 -1;00474 -1;00595 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00031 P001.0442;00167 P001.0583;00289 P001.0445;00474 P001.0582;00595 P001.0447"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6878987) 67108864, degreeTerms% "00027 1;00028 -1;00235 -1;00411 -1;00474 -1;00595 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00028 P001.0442;00235 P001.0450;00411 P001.0449;00474 P001.0582;00595 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5285) 1048576, degreeTerms% "00115 1;00128 -1;00728 -1;00950 -1;00878 -1;01525 -1;00943 -1;01625 -1;01522 -1;01777 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00128 P001.0448;00728 P001.0584;00878 P001.0585;00943 P001.0586;01522 P001.0587;00950 P001.0588;01525 P001.0589;01625 P001.0590;01777 P001.0591"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1629953) 67108864, degreeTerms% "00115 1;00116 -1;00816 -1;00950 -1;01277 -1;01525 -1;01377 -1;01625 -1;01696 -1;01777 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00116 P001.0448;00816 P001.0592;00950 P001.0588;01277 P001.0593;01525 P001.0589;01377 P001.0594;01625 P001.0590;01696 P001.0595;01777 P001.0591"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1223381) 67108864, degreeTerms% "00115 1;00121 -1;00751 -1;00878 -1;01277 -1;01525 -1;01274 -1;01522 -1;01696 -1;01777 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00121 P001.0448;00751 P001.0596;00878 P001.0585;01274 P001.0597;01522 P001.0587;01277 P001.0593;01525 P001.0589;01696 P001.0595;01777 P001.0591"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1236503) 33554432, degreeTerms% "00115 1;00118 -1;00804 -1;00943 -1;01377 -1;01625 -1;01274 -1;01522 -1;01696 -1;01777 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00118 P001.0448;00804 P001.0598;00943 P001.0586;01274 P001.0597;01522 P001.0587;01377 P001.0594;01625 P001.0590;01696 P001.0595;01777 P001.0591"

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

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2948881) 67108864, degreeTerms% "00812 1;00821 -1;03815 -1;04028 -1;04101 -1;04600 -1;04787 -1;05309 -1;05584 -1;06512 -1;04820 -1;05344 -1;05619 -1;06554 -1;07159 -1;07532 -1;07681 -1;08045 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00821 P001.0452;03815 P001.0501;04028 P001.0502;04101 P004.1523;04600 P004.1524;04787 P001.0486;05309 P001.0488;05584 P001.0490;06512 P001.0492;04820 P001.0505;05344 P001.0506;05619 P001.0507;06554 P001.0508;07159 P001.0494;07532 P001.0496;07681 P001.0498;08045 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1143851) 33554432, degreeTerms% "00812 1;00816 -1;03886 -1;04028 -1;04518 -1;04600 -1;05017 -1;05309 -1;06260 -1;06512 -1;05049 -1;05344 -1;06302 -1;06554 -1;07442 -1;07532 -1;07845 -1;08045 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00816 P001.0452;03886 P001.0509;04028 P001.0502;04518 P001.0510;04600 P004.1524;05017 P001.0487;05309 P001.0488;06260 P001.0491;06512 P001.0492;05049 P001.0511;05344 P001.0506;06302 P001.0512;06554 P001.0508;07442 P001.0495;07532 P001.0496;07845 P001.0499;08045 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1750623) 67108864, degreeTerms% "00812 1;00815 -1;03926 -1;04101 -1;04518 -1;04600 -1;05411 -1;05584 -1;06260 -1;06512 -1;05451 -1;05619 -1;06302 -1;06554 -1;07597 -1;07681 -1;07845 -1;08045 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00815 P001.0452;03926 P001.0513;04101 P004.1523;04518 P001.0510;04600 P004.1524;05411 P001.0489;05584 P001.0490;06260 P001.0491;06512 P001.0492;05451 P001.0514;05619 P001.0507;06302 P001.0512;06554 P001.0508;07597 P001.0497;07681 P001.0498;07845 P001.0499;08045 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (848127) 16777216, degreeTerms% "00812 1;00814 -1;04698 -1;04787 -1;05017 -1;05309 -1;05411 -1;05584 -1;06260 -1;06512 -1;07041 -1;07159 -1;07442 -1;07532 -1;07597 -1;07681 -1;07845 -1;08045 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00814 P001.0452;04698 P001.0485;04787 P001.0486;05017 P001.0487;05309 P001.0488;05411 P001.0489;05584 P001.0490;06260 P001.0491;06512 P001.0492;07041 P001.0493;07159 P001.0494;07442 P001.0495;07532 P001.0496;07597 P001.0497;07681 P001.0498;07845 P001.0499;08045 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (821579) 67108864, degreeTerms% "00812 1;00813 -1;04730 -1;04820 -1;05049 -1;05344 -1;05451 -1;05619 -1;06302 -1;06554 -1;07041 -1;07159 -1;07442 -1;07532 -1;07597 -1;07681 -1;07845 -1;08045 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00813 P001.0452;04730 P004.1525;04820 P001.0505;05049 P001.0511;05344 P001.0506;05451 P001.0514;05619 P001.0507;06302 P001.0512;06554 P001.0508;07041 P001.0493;07159 P001.0494;07442 P001.0495;07532 P001.0496;07597 P001.0497;07681 P001.0498;07845 P001.0499;08045 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-58333750677549919419255753061488647) 1734876187857949281382752086000664576, degreeTerms% "03882 1;03887 -1;15959 -1;16029 -1;16271 -2;16450 -2;17672 -1;17757 -1;16408 -1;16460 -1;18034 -2;18419 -2;18999 -1;19481 -1;16412 -1;16463 -1;18040 -2;18425 -2;19004 -1;19487 -1;17745 -1;17763 -1;19464 -2;19503 -2;19974 -1;19995 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03887 P004.1507;15959 P004.1458;16029 P004.1459;16271 P004.1460;16450 P004.1461;16271 P004.1462;16450 P004.1463;17672 P004.1464;17757 P004.1465;16408 P004.1466;16460 P004.1467;18034 P004.1468;18419 P004.1469;18034 P004.1470;18419 P004.1471;18999 P004.1472;19481 P004.1473;16412 P004.1474;16463 P004.1475;18040 P004.1476;18425 P004.1477;18040 P004.1478;18425 P004.1479;19004 P004.1480;19487 P004.1481;17745 P004.1482;17763 P004.1483;19464 P004.1484;19503 P004.1485;19464 P004.1486;19503 P004.1487;19974 P004.1488;19995 P004.1489"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1832463728855939956123889652129937319) 24288266630011289939358529204009304064, degreeTerms% "03882 1;03886 -1;15962 -1;16029 -1;16403 -2;16450 -2;17737 -1;17757 -1;16276 -1;16460 -1;18045 -2;18419 -2;19442 -1;19481 -1;16279 -1;16463 -1;18049 -2;18425 -2;19448 -1;19487 -1;17675 -1;17763 -1;19015 -2;19503 -2;19977 -1;19995 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03886 P004.1507;15962 P004.1508;16029 P004.1459;16403 P004.1492;16450 P004.1461;16403 P004.1509;16450 P004.1463;17737 P004.1494;17757 P004.1465;16276 P004.1510;16460 P004.1467;18045 P004.1496;18419 P004.1469;18045 P004.1511;18419 P004.1471;19442 P004.1498;19481 P004.1473;16279 P004.1512;16463 P004.1475;18049 P004.1500;18425 P004.1477;18049 P004.1513;18425 P004.1479;19448 P004.1502;19487 P004.1481;17675 P004.1514;17763 P004.1483;19015 P004.1504;19503 P004.1485;19015 P004.1515;19503 P004.1487;19977 P004.1506;19995 P004.1489"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_121_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (160069745409352880784913380527474165) 6072066657502822484839632301002326016, degreeTerms% "03882 1;03885 -1;16219 -1;16271 -1;16403 -1;16450 -1;17657 -1;17672 -1;17737 -1;17757 -1;17979 -1;18034 -1;18045 -1;18419 -1;18968 -1;18999 -1;19442 -1;19481 -1;17985 -1;18040 -1;18049 -1;18425 -1;18973 -1;19004 -1;19448 -1;19487 -1;18984 -1;19464 -1;19015 -1;19503 -1;19949 -1;19974 -1;19977 -1;19995 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03885 P004.1516;16219 P004.1491;16271 P004.1460;16403 P004.1492;16450 P004.1461;17657 P004.1493;17672 P004.1464;17737 P004.1494;17757 P004.1465;17979 P004.1495;18034 P004.1468;18045 P004.1496;18419 P004.1469;18968 P004.1497;18999 P004.1472;19442 P004.1498;19481 P004.1473;17985 P004.1499;18040 P004.1476;18049 P004.1500;18425 P004.1477;18973 P004.1501;19004 P004.1480;19448 P004.1502;19487 P004.1481;18984 P004.1503;19464 P004.1484;19015 P004.1504;19503 P004.1485;19949 P004.1505;19974 P004.1488;19977 P004.1506;19995 P004.1489"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01840
end
end

/- ENReplay.Batches.Degree.B0029 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows01856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (110569) 4194304, degreeTerms% "03882 1;03885 -1;16219 -1;16271 -1;16403 -1;16450 -1;17657 -1;17672 -1;17737 -1;17757 -1;17979 -1;18034 -1;18045 -1;18419 -1;18968 -1;18999 -1;19442 -1;19481 -1;17985 -1;18040 -1;18049 -1;18425 -1;18973 -1;19004 -1;19448 -1;19487 -1;18984 -1;19464 -1;19015 -1;19503 -1;19949 -1;19974 -1;19977 -1;19995 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03885 P004.1516;16219 P004.1491;16271 P004.1460;16403 P004.1492;16450 P004.1461;17657 P004.1493;17672 P004.1464;17737 P004.1494;17757 P004.1465;17979 P004.1495;18034 P004.1468;18045 P004.1496;18419 P004.1469;18968 P004.1497;18999 P004.1472;19442 P004.1498;19481 P004.1473;17985 P004.1499;18040 P004.1476;18049 P004.1500;18425 P004.1477;18973 P004.1501;19004 P004.1480;19448 P004.1502;19487 P004.1481;18984 P004.1503;19464 P004.1484;19015 P004.1504;19503 P004.1485;19949 P004.1505;19974 P004.1488;19977 P004.1506;19995 P004.1489"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-380551968913934927683683651165771415) 8096088876670429979786176401336434688, degreeTerms% "03882 1;03884 -1;16224 -1;16408 -1;16276 -1;16460 -1;17979 -2;18034 -2;18045 -2;18419 -2;18968 -1;18999 -1;19442 -1;19481 -1;17661 -1;17745 -1;17675 -1;17763 -1;18984 -2;19464 -2;19015 -2;19503 -2;19949 -1;19974 -1;19977 -1;19995 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03884 P004.1507;16224 P004.1517;16408 P004.1466;16276 P004.1510;16460 P004.1467;17979 P004.1495;18034 P004.1468;18045 P004.1496;18419 P004.1469;17979 P004.1518;18034 P004.1470;18045 P004.1511;18419 P004.1471;18968 P004.1497;18999 P004.1472;19442 P004.1498;19481 P004.1473;17661 P004.1519;17745 P004.1482;17675 P004.1514;17763 P004.1483;18984 P004.1503;19464 P004.1484;19015 P004.1504;19503 P004.1485;18984 P004.1520;19464 P004.1486;19015 P004.1515;19503 P004.1487;19949 P004.1505;19974 P004.1488;19977 P004.1506;19995 P004.1489"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_121_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (41341) 4194304, degreeTerms% "03882 1;03883 -1;16227 -1;16412 -1;16279 -1;16463 -1;17985 -2;18040 -2;18049 -2;18425 -2;18973 -1;19004 -1;19448 -1;19487 -1;17661 -1;17745 -1;17675 -1;17763 -1;18984 -2;19464 -2;19015 -2;19503 -2;19949 -1;19974 -1;19977 -1;19995 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03883 P004.1507;16227 P004.1521;16412 P004.1474;16279 P004.1512;16463 P004.1475;17985 P004.1499;18040 P004.1476;18049 P004.1500;18425 P004.1477;17985 P004.1522;18040 P004.1478;18049 P004.1513;18425 P004.1479;18973 P004.1501;19004 P004.1480;19448 P004.1502;19487 P004.1481;17661 P004.1519;17745 P004.1482;17675 P004.1514;17763 P004.1483;18984 P004.1503;19464 P004.1484;19015 P004.1504;19503 P004.1485;18984 P004.1520;19464 P004.1486;19015 P004.1515;19503 P004.1487;19949 P004.1505;19974 P004.1488;19977 P004.1506;19995 P004.1489"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_121_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-11997061) 67108864, degreeTerms% "00056 1;00062 -1;00150 -1;00348 -2;00623 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00062 P001.0442;00150 P001.0448;00348 P001.0445;00348 P001.0449;00623 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00056 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3213741) 67108864, degreeTerms% "00056 1;00057 -1;00200 -1;00348 -1;00502 -1;00623 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00057 P001.0599;00200 P001.0444;00348 P001.0445;00502 P001.0446;00623 P001.0447"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3213741) 67108864, degreeTerms% "00056 1;00057 -1;00200 -1;00348 -1;00502 -1;00623 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00139 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1107393) 33554432, degreeTerms% "00139 1;00152 -1;00739 -1;00963 -1;00906 -2;01562 -2;01543 -1;01793 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00152 P001.0448;00739 P001.0584;00906 P001.0585;00906 P001.0586;01543 P001.0587;00963 P001.0588;01562 P001.0589;01562 P001.0590;01793 P001.0591"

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00139 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4036605) 67108864, degreeTerms% "00139 1;00140 -1;00833 -1;00963 -1;01314 -2;01562 -2;01712 -1;01793 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00140 P001.0448;00833 P001.0592;00963 P001.0588;01314 P001.0593;01562 P001.0589;01314 P001.0594;01562 P001.0590;01712 P001.0595;01793 P001.0591"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00139 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (170183) 16777216, degreeTerms% "00139 1;00143 -1;00767 -1;00906 -1;01314 -1;01562 -1;01295 -1;01543 -1;01712 -1;01793 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00143 P001.0600;00767 P001.0596;00906 P001.0585;01295 P001.0597;01543 P001.0587;01314 P001.0593;01562 P001.0589;01712 P001.0595;01793 P001.0591"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (170183) 16777216, degreeTerms% "00139 1;00143 -1;00767 -1;00906 -1;01314 -1;01562 -1;01295 -1;01543 -1;01712 -1;01793 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00830 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-750781) 33554432, degreeTerms% "00830 1;00837 -1;03821 -1;04034 -1;04106 -1;04605 -1;04800 -2;05316 -2;05591 -2;06519 -2;07165 -1;07538 -1;07687 -1;08051 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00837 P001.0452;03821 P001.0501;04034 P001.0502;04106 P004.1523;04605 P004.1524;04800 P001.0486;05316 P001.0488;05591 P001.0490;06519 P001.0492;04800 P001.0505;05316 P001.0506;05591 P001.0507;06519 P001.0508;07165 P001.0494;07538 P001.0496;07687 P001.0498;08051 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00830 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-222179) 8388608, degreeTerms% "00830 1;00833 -1;03891 -1;04034 -1;04523 -1;04605 -1;05024 -2;05316 -2;06267 -2;06519 -2;07448 -1;07538 -1;07851 -1;08051 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00833 P001.0452;03891 P001.0509;04034 P001.0502;04523 P001.0510;04605 P004.1524;05024 P001.0487;05316 P001.0488;06267 P001.0491;06519 P001.0492;05024 P001.0511;05316 P001.0506;06267 P001.0512;06519 P001.0508;07448 P001.0495;07538 P001.0496;07851 P001.0499;08051 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00830 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-209527) 4194304, degreeTerms% "00830 1;00832 -1;03932 -1;04106 -1;04523 -1;04605 -1;05423 -2;05591 -2;06267 -2;06519 -2;07603 -1;07687 -1;07851 -1;08051 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00832 P001.0452;03932 P001.0513;04106 P004.1523;04523 P001.0510;04605 P004.1524;05423 P001.0489;05591 P001.0490;06267 P001.0491;06519 P001.0492;05423 P001.0514;05591 P001.0507;06267 P001.0512;06519 P001.0508;07603 P001.0497;07687 P001.0498;07851 P001.0499;08051 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00830 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (837737) 33554432, degreeTerms% "00830 1;00831 -1;04710 -1;04800 -1;05024 -1;05316 -1;05423 -1;05591 -1;06267 -1;06519 -1;07047 -1;07165 -1;07448 -1;07538 -1;07603 -1;07687 -1;07851 -1;08051 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00831 P001.0484;04710 P001.0485;04800 P001.0486;05024 P001.0487;05316 P001.0488;05423 P001.0489;05591 P001.0490;06267 P001.0491;06519 P001.0492;07047 P001.0493;07165 P001.0494;07448 P001.0495;07538 P001.0496;07603 P001.0497;07687 P001.0498;07851 P001.0499;08051 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (837737) 33554432, degreeTerms% "00830 1;00831 -1;04710 -1;04800 -1;05024 -1;05316 -1;05423 -1;05591 -1;06267 -1;06519 -1;07047 -1;07165 -1;07448 -1;07538 -1;07603 -1;07687 -1;07851 -1;08051 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03888 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-638848302280585338095639853909) 10141204801825835211973625643008, degreeTerms% "03888 1;03892 -1;15960 -1;16030 -1;16272 -2;16451 -2;17673 -1;17758 -1;16410 -2;16461 -2;18035 -4;18420 -4;19000 -2;19482 -2;17746 -1;17764 -1;19465 -2;19504 -2;19975 -1;19996 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03892 P004.1507;15960 P004.1458;16030 P004.1459;16272 P004.1460;16451 P004.1461;16272 P004.1462;16451 P004.1463;17673 P004.1464;17758 P004.1465;16410 P004.1466;16461 P004.1467;18035 P004.1468;18420 P004.1469;18035 P004.1470;18420 P004.1471;19000 P004.1472;19482 P004.1473;16410 P004.1474;16461 P004.1475;18035 P004.1476;18420 P004.1477;18035 P004.1478;18420 P004.1479;19000 P004.1480;19482 P004.1481;17746 P004.1482;17764 P004.1483;19465 P004.1484;19504 P004.1485;19465 P004.1486;19504 P004.1487;19975 P004.1488;19996 P004.1489"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03888 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1551019454701880103126183574045) 20282409603651670423947251286016, degreeTerms% "03888 1;03891 -1;15963 -1;16030 -1;16404 -2;16451 -2;17738 -1;17758 -1;16277 -2;16461 -2;18046 -4;18420 -4;19443 -2;19482 -2;17676 -1;17764 -1;19016 -2;19504 -2;19978 -1;19996 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03891 P004.1507;15963 P004.1508;16030 P004.1459;16404 P004.1492;16451 P004.1461;16404 P004.1509;16451 P004.1463;17738 P004.1494;17758 P004.1465;16277 P004.1510;16461 P004.1467;18046 P004.1496;18420 P004.1469;18046 P004.1511;18420 P004.1471;19443 P004.1498;19482 P004.1473;16277 P004.1512;16461 P004.1475;18046 P004.1500;18420 P004.1477;18046 P004.1513;18420 P004.1479;19443 P004.1502;19482 P004.1481;17676 P004.1514;17764 P004.1483;19016 P004.1504;19504 P004.1485;19016 P004.1515;19504 P004.1487;19978 P004.1506;19996 P004.1489"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_121_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03888 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4694155) 67108864, degreeTerms% "03888 1;03890 -1;16220 -1;16272 -1;16404 -1;16451 -1;17658 -1;17673 -1;17738 -1;17758 -1;17980 -2;18035 -2;18046 -2;18420 -2;18969 -2;19000 -2;19443 -2;19482 -2;18985 -1;19465 -1;19016 -1;19504 -1;19950 -1;19975 -1;19978 -1;19996 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03890 P004.1516;16220 P004.1491;16272 P004.1460;16404 P004.1492;16451 P004.1461;17658 P004.1493;17673 P004.1464;17738 P004.1494;17758 P004.1465;17980 P004.1495;18035 P004.1468;18046 P004.1496;18420 P004.1469;18969 P004.1497;19000 P004.1472;19443 P004.1498;19482 P004.1473;17980 P004.1499;18035 P004.1476;18046 P004.1500;18420 P004.1477;18969 P004.1501;19000 P004.1480;19443 P004.1502;19482 P004.1481;18985 P004.1503;19465 P004.1484;19016 P004.1504;19504 P004.1485;19950 P004.1505;19975 P004.1488;19978 P004.1506;19996 P004.1489"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4694155) 67108864, degreeTerms% "03888 1;03890 -1;16220 -1;16272 -1;16404 -1;16451 -1;17658 -1;17673 -1;17738 -1;17758 -1;17980 -2;18035 -2;18046 -2;18420 -2;18969 -2;19000 -2;19443 -2;19482 -2;18985 -1;19465 -1;19016 -1;19504 -1;19950 -1;19975 -1;19978 -1;19996 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03888 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1796109) 67108864, degreeTerms% "03888 1;03889 -1;16225 -1;16410 -1;16277 -1;16461 -1;17980 -2;18035 -2;18046 -2;18420 -2;18969 -1;19000 -1;19443 -1;19482 -1;17662 -1;17746 -1;17676 -1;17764 -1;18985 -2;19465 -2;19016 -2;19504 -2;19950 -1;19975 -1;19978 -1;19996 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03889 P004.1526;16225 P004.1517;16410 P004.1466;16277 P004.1510;16461 P004.1467;17980 P004.1495;18035 P004.1468;18046 P004.1496;18420 P004.1469;17980 P004.1518;18035 P004.1470;18046 P004.1511;18420 P004.1471;18969 P004.1497;19000 P004.1472;19443 P004.1498;19482 P004.1473;17662 P004.1519;17746 P004.1482;17676 P004.1514;17764 P004.1483;18985 P004.1503;19465 P004.1484;19016 P004.1504;19504 P004.1485;18985 P004.1520;19465 P004.1486;19016 P004.1515;19504 P004.1487;19950 P004.1505;19975 P004.1488;19978 P004.1506;19996 P004.1489"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_121_4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (1796109) 67108864, degreeTerms% "03888 1;03889 -1;16225 -1;16410 -1;16277 -1;16461 -1;17980 -2;18035 -2;18046 -2;18420 -2;18969 -1;19000 -1;19443 -1;19482 -1;17662 -1;17746 -1;17676 -1;17764 -1;18985 -2;19465 -2;19016 -2;19504 -2;19950 -1;19975 -1;19978 -1;19996 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00266 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2879735) 67108864, degreeTerms% "00266 1;00268 -1;00858 -1;01271 -1;01406 -1;02200 -2;01936 -1;02768 -1;03084 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00268 P001.0451;00858 P001.0452;01271 P001.0453;01406 P001.0454;02200 P001.0455;01936 P001.0456;02200 P001.0457;02768 P001.0458;03084 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00266 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2879735) 67108864, degreeTerms% "00266 1;00268 -1;00858 -1;01271 -1;01936 -1;02200 -2;01406 -1;02768 -1;03084 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00268 P001.0451;00858 P001.0452;01271 P001.0453;01406 P001.0454;02200 P001.0455;01936 P001.0456;02200 P001.0457;02768 P001.0458;03084 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00266 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1729893) 67108864, degreeTerms% "00266 1;00267 -1;01065 -1;01406 -1;01936 -1;02200 -1;02545 -1;02768 -2;03084 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00267 P001.0451;01065 P001.0475;01406 P001.0454;01936 P001.0461;02200 P001.0455;02545 P001.0476;02768 P001.0458;02768 P001.0463;03084 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00266 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1729893) 67108864, degreeTerms% "00266 1;00267 -1;01065 -1;01936 -1;01406 -1;02200 -1;02545 -1;02768 -2;03084 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00267 P001.0451;01065 P001.0475;01406 P001.0454;01936 P001.0461;02200 P001.0455;02545 P001.0476;02768 P001.0458;02768 P001.0463;03084 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00849 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1644129) 67108864, degreeTerms% "00849 1;00853 -1;03896 -1;04048 -1;05035 -1;05330 -1;05054 -1;05358 -1;07466 -1;07556 -1;04530 -1;04618 -1;06295 -1;06547 -1;06330 -1;06582 -1;07858 -1;08058 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00853 P001.0452;03896 P001.0509;04048 P001.0502;04530 P001.0510;04618 P001.0504;05035 P001.0487;05330 P001.0488;06295 P001.0491;06547 P001.0492;05054 P001.0511;05358 P001.0506;06330 P001.0512;06582 P001.0508;07466 P001.0495;07556 P001.0496;07858 P001.0499;08058 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00849 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3968441) 67108864, degreeTerms% "00849 1;00858 -1;03827 -1;04048 -1;04807 -1;05330 -1;04826 -1;05358 -1;07186 -1;07556 -1;04113 -1;04618 -1;05612 -1;06547 -1;05640 -1;06582 -1;07703 -1;08058 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00858 P001.0452;03827 P001.0501;04048 P001.0502;04113 P001.0503;04618 P001.0504;04807 P001.0486;05330 P001.0488;05612 P001.0490;06547 P001.0492;04826 P001.0505;05358 P001.0506;05640 P001.0507;06582 P001.0508;07186 P001.0494;07556 P001.0496;07703 P001.0498;08058 P001.0500"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00849 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1255665) 16777216, degreeTerms% "00849 1;00851 -1;04724 -1;05035 -1;04807 -1;05330 -1;07068 -1;07466 -1;07186 -1;07556 -1;05437 -1;06295 -1;05612 -1;06547 -1;07619 -1;07858 -1;07703 -1;08058 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00851 P001.0452;04724 P001.0485;04807 P001.0486;05035 P001.0487;05330 P001.0488;05437 P001.0489;05612 P001.0490;06295 P001.0491;06547 P001.0492;07068 P001.0493;07186 P001.0494;07466 P001.0495;07556 P001.0496;07619 P001.0497;07703 P001.0498;07858 P001.0499;08058 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00849 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3295307) 33554432, degreeTerms% "00849 1;00850 -1;04737 -1;05054 -1;04826 -1;05358 -1;07068 -1;07466 -1;07186 -1;07556 -1;05461 -1;06330 -1;05640 -1;06582 -1;07619 -1;07858 -1;07703 -1;08058 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00850 P001.0452;04737 P001.0515;04826 P001.0505;05054 P001.0511;05358 P001.0506;05461 P001.0514;05640 P001.0507;06330 P001.0512;06582 P001.0508;07068 P001.0493;07186 P001.0494;07466 P001.0495;07556 P001.0496;07619 P001.0497;07703 P001.0498;07858 P001.0499;08058 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00849 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6932585) 67108864, degreeTerms% "00849 1;00852 -1;03939 -1;04530 -1;04113 -1;04618 -1;05437 -1;06295 -1;05612 -1;06547 -1;05461 -1;06330 -1;05640 -1;06582 -1;07619 -1;07858 -1;07703 -1;08058 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00852 P001.0452;03939 P001.0513;04113 P001.0503;04530 P001.0510;04618 P001.0504;05437 P001.0489;05612 P001.0490;06295 P001.0491;06547 P001.0492;05461 P001.0514;05640 P001.0507;06330 P001.0512;06582 P001.0508;07619 P001.0497;07703 P001.0498;07858 P001.0499;08058 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03893 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-34283187177628303018495571935) 5070602400912917605986812821504, degreeTerms% "03893 1;03896 -1;15961 -1;16031 -1;16273 -1;16453 -2;16274 -1;16454 -2;17674 -1;17760 -2;16405 -1;18036 -1;18421 -1;18037 -1;18422 -2;19003 -1;19486 -2;16406 -1;18041 -1;18042 -1;18426 -1;19007 -1;19491 -2;17740 -1;19447 -1;19452 -1;19976 -1;19997 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03896 P004.1457;15961 P004.1458;16031 P004.1459;16273 P004.1460;16453 P004.1461;16274 P004.1462;16454 P004.1463;17674 P004.1464;17760 P004.1465;16405 P004.1466;16453 P004.1467;18036 P004.1468;18421 P004.1469;18037 P004.1470;18422 P004.1471;19003 P004.1472;19486 P004.1473;16406 P004.1474;16454 P004.1475;18041 P004.1476;18422 P004.1527;18042 P004.1478;18426 P004.1479;19007 P004.1480;19491 P004.1481;17740 P004.1482;17760 P004.1483;19447 P004.1484;19486 P004.1485;19452 P004.1486;19491 P004.1487;19976 P004.1488;19997 P004.1489"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03893 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-453735) 67108864, degreeTerms% "03893 1;03896 -1;15961 -1;16031 -1;16405 -1;16453 -2;16406 -1;16454 -2;17740 -1;17760 -2;16273 -1;18036 -1;18421 -1;18041 -1;18422 -2;19447 -1;19486 -2;16274 -1;18037 -1;18042 -1;18426 -1;19452 -1;19491 -2;17674 -1;19003 -1;19007 -1;19976 -1;19997 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03896 P004.1457;15961 P004.1458;16031 P004.1459;16273 P004.1460;16453 P004.1461;16274 P004.1462;16454 P004.1463;17674 P004.1464;17760 P004.1465;16405 P004.1466;16453 P004.1467;18036 P004.1468;18421 P004.1469;18037 P004.1470;18422 P004.1471;19003 P004.1472;19486 P004.1473;16406 P004.1474;16454 P004.1475;18041 P004.1476;18422 P004.1527;18042 P004.1478;18426 P004.1479;19007 P004.1480;19491 P004.1481;17740 P004.1482;17760 P004.1483;19447 P004.1484;19486 P004.1485;19452 P004.1486;19491 P004.1487;19976 P004.1488;19997 P004.1489"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03893 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-54842049028834490897678408997745) 3833375415090165710126030493057024, degreeTerms% "03893 1;03895 -1;16221 -1;16273 -1;16405 -1;16453 -1;17659 -1;17674 -1;17740 -1;17760 -1;17981 -1;18036 -2;18421 -1;18972 -2;19003 -2;19447 -2;19486 -2;17982 -1;18041 -1;18037 -1;18422 -1;18976 -1;19007 -1;19452 -1;19491 -1;19951 -1;19976 -2;19997 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03895 P004.1457;16221 P004.1491;16273 P004.1460;16405 P004.1492;16453 P004.1461;17659 P004.1493;17674 P004.1464;17740 P004.1494;17760 P004.1465;17981 P004.1495;18036 P004.1468;18036 P004.1496;18421 P004.1469;18972 P004.1497;19003 P004.1472;19447 P004.1498;19486 P004.1473;17982 P004.1528;18041 P004.1476;18037 P004.1500;18422 P004.1527;18976 P004.1501;19007 P004.1480;19452 P004.1502;19491 P004.1481;18972 P004.1503;19447 P004.1484;19003 P004.1504;19486 P004.1485;19951 P004.1505;19976 P004.1488;19976 P004.1506;19997 P004.1489"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03893 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-342707) 67108864, degreeTerms% "03893 1;03894 -1;16222 -1;16274 -1;16406 -1;16454 -1;17659 -1;17674 -1;17740 -1;17760 -1;17982 -1;18037 -1;18041 -1;18422 -1;18972 -1;19003 -1;19447 -1;19486 -1;17986 -1;18042 -2;18426 -1;18976 -2;19007 -2;19452 -2;19491 -2;19951 -1;19976 -2;19997 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03894 P004.1457;16222 P004.1529;16274 P004.1462;16406 P004.1509;16454 P004.1463;17659 P004.1493;17674 P004.1464;17740 P004.1494;17760 P004.1465;17982 P004.1518;18037 P004.1470;18041 P004.1511;18422 P004.1471;18972 P004.1497;19003 P004.1472;19447 P004.1498;19486 P004.1473;17986 P004.1522;18042 P004.1478;18042 P004.1513;18426 P004.1479;18976 P004.1501;19007 P004.1480;19452 P004.1502;19491 P004.1481;18976 P004.1520;19452 P004.1486;19007 P004.1515;19491 P004.1487;19951 P004.1505;19976 P004.1488;19976 P004.1506;19997 P004.1489"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_121_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03893 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-960091) 67108864, degreeTerms% "03893 1;03895 -1;16221 -1;16405 -1;16273 -1;16453 -1;17981 -1;18036 -2;18421 -1;17982 -1;18037 -1;18041 -1;18422 -1;18972 -2;19003 -2;19447 -2;19486 -2;17659 -1;17740 -1;17674 -1;17760 -1;18976 -1;19452 -1;19007 -1;19491 -1;19951 -1;19976 -2;19997 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03895 P004.1457;16221 P004.1491;16273 P004.1460;16405 P004.1492;16453 P004.1461;17659 P004.1493;17674 P004.1464;17740 P004.1494;17760 P004.1465;17981 P004.1495;18036 P004.1468;18036 P004.1496;18421 P004.1469;18972 P004.1497;19003 P004.1472;19447 P004.1498;19486 P004.1473;17982 P004.1528;18041 P004.1476;18037 P004.1500;18422 P004.1527;18976 P004.1501;19007 P004.1480;19452 P004.1502;19491 P004.1481;18972 P004.1503;19447 P004.1484;19003 P004.1504;19486 P004.1485;19951 P004.1505;19976 P004.1488;19976 P004.1506;19997 P004.1489"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03893 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-342707) 67108864, degreeTerms% "03893 1;03894 -1;16222 -1;16406 -1;16274 -1;16454 -1;17982 -1;18041 -1;18037 -1;18422 -1;17986 -1;18042 -2;18426 -1;18976 -2;19007 -2;19452 -2;19491 -2;17659 -1;17740 -1;17674 -1;17760 -1;18972 -1;19447 -1;19003 -1;19486 -1;19951 -1;19976 -2;19997 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03894 P004.1457;16222 P004.1529;16274 P004.1462;16406 P004.1509;16454 P004.1463;17659 P004.1493;17674 P004.1464;17740 P004.1494;17760 P004.1465;17982 P004.1518;18037 P004.1470;18041 P004.1511;18422 P004.1471;18972 P004.1497;19003 P004.1472;19447 P004.1498;19486 P004.1473;17986 P004.1522;18042 P004.1478;18042 P004.1513;18426 P004.1479;18976 P004.1501;19007 P004.1480;19452 P004.1502;19491 P004.1481;18976 P004.1520;19452 P004.1486;19007 P004.1515;19491 P004.1487;19951 P004.1505;19976 P004.1488;19976 P004.1506;19997 P004.1489"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_121_3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00007 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2727333) 33554432, degreeTerms% "00007 1;00008 -1;00040 -1;00087 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00008 P001.0469;00040 P001.0470;00087 P001.0443"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00007 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3272373) 33554432, degreeTerms% "00007 1;00010 -1;00034 -1;00087 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00010 P001.0469;00034 P001.0442;00087 P001.0443"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00022 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3072231) 67108864, degreeTerms% "00022 1;00025 -1;00174 -1;00478 -1;00286 -1;00583 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00025 P001.0442;00174 P001.0444;00286 P001.0445;00478 P001.0446;00583 P001.0447"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00022 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6523407) 67108864, degreeTerms% "00022 1;00023 -1;00227 -1;00478 -1;00404 -1;00583 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00023 P001.0442;00227 P001.0450;00404 P001.0472;00478 P001.0446;00583 P001.0447"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00022 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3856159) 33554432, degreeTerms% "00022 1;00035 -1;00124 -1;00286 -1;00404 -1;00583 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00035 P001.0442;00124 P001.0471;00286 P001.0445;00404 P001.0472;00583 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00217 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3194705) 33554432, degreeTerms% "00217 1;00218 -1;01017 -1;01423 -1;01963 -1;02244 -1;02518 -1;02777 -1;02719 -1;03057 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00218 P001.0464;01017 P001.0474;01963 P001.0456;01423 P001.0466;02244 P001.0457;02518 P001.0467;02719 P001.0458;02777 P001.0517;03057 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00217 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1333287) 16777216, degreeTerms% "00217 1;00227 -1;00866 -1;01423 -1;01240 -1;02244 -1;01903 -1;02777 -1;02151 -1;03057 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00227 P001.0464;00866 P001.0465;01240 P001.0453;01903 P001.0461;02151 P001.0455;01423 P001.0466;02244 P001.0457;02777 P001.0517;03057 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00217 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (229061) 16777216, degreeTerms% "00217 1;00237 -1;00807 -1;01963 -1;01240 -1;02244 -1;01374 -1;02719 -1;02151 -1;03057 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00237 P001.0464;00807 P001.0452;01240 P001.0453;01374 P001.0454;02151 P001.0455;01963 P001.0456;02244 P001.0457;02719 P001.0458;03057 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00217 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-7619453) 67108864, degreeTerms% "00217 1;00221 -1;01075 -1;02518 -1;01903 -1;02777 -1;01374 -1;02719 -1;02151 -1;03057 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00221 P001.0464;01075 P001.0460;01374 P001.0454;01903 P001.0461;02151 P001.0455;02518 P001.0467;02719 P001.0458;02777 P001.0517;03057 P001.0459"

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1142761) 16777216, degreeTerms% "00031 1;00040 -1;00130 -1;00295 -1;00412 -1;00598 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00040 P001.0442;00130 P001.0448;00295 P001.0445;00412 P001.0449;00598 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-5716127) 67108864, degreeTerms% "00031 1;00034 -1;00177 -1;00295 -1;00486 -1;00598 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00034 P001.0442;00177 P001.0444;00295 P001.0445;00486 P001.0582;00598 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5784317) 33554432, degreeTerms% "00031 1;00032 -1;00236 -1;00412 -1;00486 -1;00598 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00032 P001.0442;00236 P001.0450;00412 P001.0449;00486 P001.0582;00598 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00168 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (12465) 8388608, degreeTerms% "00168 1;00174 -1;00762 -1;01291 -1;01115 -1;02045 -1;01840 -1;02638 -1;02039 -1;03026 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00174 P001.0464;00762 P001.0465;01115 P001.0453;01840 P001.0461;02039 P001.0455;01291 P001.0466;02045 P001.0457;02638 P001.0463;03026 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00168 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-619961) 33554432, degreeTerms% "00168 1;00169 -1;01016 -1;01291 -1;01845 -1;02045 -1;02517 -1;02638 -1;02624 -1;03026 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00169 P001.0464;01016 P001.0468;01845 P001.0607;01291 P001.0466;02045 P001.0457;02517 P001.0462;02624 P001.0458;02638 P001.0463;03026 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00168 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-9253) 1048576, degreeTerms% "00168 1;00178 -1;00757 -1;01115 -1;01845 -1;02045 -1;01279 -1;02039 -1;02624 -1;03026 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00178 P001.0464;00757 P001.0484;01115 P001.0453;01279 P001.0454;02039 P001.0455;01845 P001.0607;02045 P001.0457;02624 P001.0458;03026 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00168 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (3242493) 33554432, degreeTerms% "00168 1;00171 -1;01004 -1;01840 -1;02517 -1;02638 -1;01279 -1;02039 -1;02624 -1;03026 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00171 P001.0464;01004 P001.0460;01279 P001.0454;01840 P001.0461;02039 P001.0455;02517 P001.0462;02624 P001.0458;02638 P001.0463;03026 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01012 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (388025) 33554432, degreeTerms% "01012 1;01017 -1;03902 -1;04215 -1;05072 -1;05827 -1;05415 -1;06262 -1;08233 -1;08718 -1;06055 -1;06387 -1;08621 -1;08891 -1;09540 -1;09711 -1;09986 -1;10183 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01017 P001.0608;03902 P001.0609;04215 P001.0610;05072 P001.0611;05827 P001.0612;05415 P001.0613;06262 P001.0614;08233 P001.0615;08718 P001.0616;06055 P001.0617;06387 P001.0618;08621 P001.0619;08891 P001.0620;09540 P001.0621;09711 P001.0622;09986 P001.0623;10183 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01012 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1270305) 67108864, degreeTerms% "01012 1;01016 -1;03953 -1;04215 -1;05176 -1;05827 -1;05973 -1;06262 -1;08543 -1;08718 -1;05483 -1;06387 -1;08315 -1;08891 -1;09604 -1;09711 -1;10034 -1;10183 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01016 P001.0608;03953 P001.0625;04215 P001.0610;05176 P001.0626;05827 P001.0612;05973 P001.0627;06262 P001.0614;08543 P001.0628;08718 P001.0616;05483 P001.0629;06387 P001.0618;08315 P001.0630;08891 P001.0620;09604 P001.0631;09711 P001.0622;10034 P001.0632;10183 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01012 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2141457) 67108864, degreeTerms% "01012 1;01015 -1;04699 -1;05072 -1;05176 -1;05827 -1;07014 -1;08233 -1;08543 -1;08718 -1;07039 -1;08621 -1;08315 -1;08891 -1;09760 -1;09986 -1;10034 -1;10183 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01015 P001.0608;04699 P001.0633;05072 P001.0611;05176 P001.0626;05827 P001.0612;07014 P001.0634;08233 P001.0615;08543 P001.0628;08718 P001.0616;07039 P001.0635;08621 P001.0619;08315 P001.0630;08891 P001.0620;09760 P001.0636;09986 P001.0623;10034 P001.0632;10183 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01012 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (4304797) 67108864, degreeTerms% "01012 1;01014 -1;04942 -1;05415 -1;05973 -1;06262 -1;07014 -1;08233 -1;08543 -1;08718 -1;09494 -1;09540 -1;09604 -1;09711 -1;09760 -1;09986 -1;10034 -1;10183 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01014 P001.0608;04942 P001.0637;05415 P001.0613;05973 P001.0627;06262 P001.0614;07014 P001.0634;08233 P001.0615;08543 P001.0628;08718 P001.0616;09494 P001.0638;09540 P001.0621;09604 P001.0631;09711 P001.0622;09760 P001.0636;09986 P001.0623;10034 P001.0632;10183 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01012 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2506957) 33554432, degreeTerms% "01012 1;01013 -1;04988 -1;06055 -1;05483 -1;06387 -1;07039 -1;08621 -1;08315 -1;08891 -1;09494 -1;09540 -1;09604 -1;09711 -1;09760 -1;09986 -1;10034 -1;10183 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01013 P001.0608;04988 P002.0644;06055 P001.0617;05483 P001.0629;06387 P001.0618;07039 P001.0635;08621 P001.0619;08315 P001.0630;08891 P001.0620;09494 P001.0638;09540 P001.0621;09604 P001.0631;09711 P001.0622;09760 P001.0636;09986 P001.0623;10034 P001.0632;10183 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00119 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-613305) 33554432, degreeTerms% "00119 1;00130 -1;00730 -1;00883 -1;00944 -2;01526 -2;01621 -1;01779 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00130 P001.0448;00730 P003.1205;00883 P001.0585;00944 P001.0586;01526 P001.0587;00944 P003.1206;01526 P001.0589;01621 P001.0590;01779 P001.0591"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00119 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2416069) 67108864, degreeTerms% "00119 1;00123 -1;00756 -1;00883 -1;01278 -2;01526 -2;01698 -1;01779 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00123 P001.0448;00756 P001.0596;00883 P001.0585;01278 P001.0597;01526 P001.0587;01278 P001.0593;01526 P001.0589;01698 P001.0595;01779 P001.0591"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00119 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1690271) 67108864, degreeTerms% "00119 1;00120 -1;00805 -1;00944 -1;01278 -1;01526 -1;01373 -1;01621 -1;01698 -1;01779 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00120 P001.0471;00805 P001.0598;00944 P001.0586;01278 P001.0597;01526 P001.0587;01373 P001.0594;01621 P001.0590;01698 P001.0595;01779 P001.0591"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (1690271) 67108864, degreeTerms% "00119 1;00120 -1;00805 -1;00944 -1;01278 -1;01526 -1;01373 -1;01621 -1;01698 -1;01779 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00753 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-112157) 67108864, degreeTerms% "00753 1;00762 -1;03797 -1;04072 -1;03969 -1;04562 -1;04753 -2;05543 -2;05215 -2;06462 -2;07131 -1;07651 -1;07499 -1;08024 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00762 P001.0452;03797 P001.0501;03969 P001.0502;04072 P001.0503;04562 P001.0504;04753 P001.0486;05215 P001.0488;05543 P001.0490;06462 P001.0492;04753 P001.0505;05215 P001.0506;05543 P001.0507;06462 P001.0508;07131 P001.0494;07499 P001.0496;07651 P001.0498;08024 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00753 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-881299) 33554432, degreeTerms% "00753 1;00755 -1;03901 -1;04072 -1;04494 -1;04562 -1;05413 -2;05543 -2;06210 -2;06462 -2;07567 -1;07651 -1;07824 -1;08024 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00755 P001.0452;03901 P001.0513;04072 P001.0503;04494 P004.1530;04562 P001.0504;05413 P004.1302;05543 P001.0490;06210 P001.0491;06462 P001.0492;05413 P004.1303;05543 P001.0507;06210 P001.0512;06462 P001.0508;07567 P001.0497;07651 P001.0498;07824 P001.0499;08024 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00753 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-326573) 16777216, degreeTerms% "00753 1;00758 -1;03874 -1;03969 -1;04494 -1;04562 -1;04991 -2;05215 -2;06210 -2;06462 -2;07409 -1;07499 -1;07824 -1;08024 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00758 P001.0452;03874 P004.1531;03969 P001.0502;04494 P004.1530;04562 P001.0504;04991 P001.0520;05215 P001.0488;06210 P001.0491;06462 P001.0492;04991 P001.0521;05215 P001.0506;06210 P001.0512;06462 P001.0508;07409 P001.0495;07499 P001.0496;07824 P001.0499;08024 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01904
end
end
