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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1193737) 16777216, degreeTerms% "06242 1;06246 -1;18025 -1;18641 -1;19440 -1;19612 -1;22714 -1;22961 -1;23246 -1;23335 -1;24761 -1;25872 -1;26602 -1;26845 -1;30490 -1;30538 -1;30981 -1;31038 -1;27477 -1;28327 -1;27841 -1;29019 -1;31380 -1;31426 -1;31736 -1;31790 -1;33093 -1;33135 -1;33204 -1;33282 -1;33561 -1;33639 -1;33717 -1;33808 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06246 R004.1464;18025 R004.1513;18641 R004.1467;19440 R004.1498;19612 R004.1468;22714 R004.1514;22961 R004.1471;23246 R004.1500;23335 R004.1472;24761 R004.1515;25872 R004.1475;26602 R004.1502;26845 R004.1476;30490 R004.1516;30538 R004.1479;30981 R004.1504;31038 R004.1480;27477 R004.1517;28327 R004.1483;27841 R004.1506;29019 R004.1484;31380 R004.1518;31426 R004.1487;31736 R004.1508;31790 R004.1488;33093 R004.1519;33135 R004.1491;33204 R004.1510;33282 R004.1492;33561 R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-266401) 67108864, degreeTerms% "06242 1;06245 -1;18438 -1;18714 -1;19511 -1;19733 -1;22714 -1;22961 -1;23246 -1;23335 -1;26075 -1;26295 -1;26989 -1;27069 -1;30490 -1;30538 -1;30981 -1;31038 -1;28438 -1;28548 -1;29088 -1;29220 -1;31380 -1;31426 -1;31736 -1;31790 -1;33313 -1;33351 -1;33417 -1;33495 -1;33561 -1;33639 -1;33717 -1;33808 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06245 R004.1464;18438 R004.1521;18714 R004.1469;19511 R004.1499;19733 R004.1470;22714 R004.1514;22961 R004.1471;23246 R004.1500;23335 R004.1472;26075 R004.1522;26295 R004.1477;26989 R004.1503;27069 R004.1478;30490 R004.1516;30538 R004.1479;30981 R004.1504;31038 R004.1480;28438 R004.1523;28548 R004.1485;29088 R004.1507;29220 R004.1486;31380 R004.1518;31426 R004.1487;31736 R004.1508;31790 R004.1488;33313 R004.1524;33351 R004.1493;33417 R004.1511;33495 R004.1494;33561 R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-7562243) 67108864, degreeTerms% "06242 1;06244 -1;21808 -1;22193 -1;24216 -1;24329 -1;24761 -1;25872 -1;26602 -1;26845 -1;26075 -1;26295 -1;26989 -1;27069 -1;30490 -1;30538 -1;30981 -1;31038 -1;32135 -1;32172 -1;32595 -1;32661 -1;33093 -1;33135 -1;33204 -1;33282 -1;33313 -1;33351 -1;33417 -1;33495 -1;33561 -1;33639 -1;33717 -1;33808 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06244 R004.1464;21808 R004.1525;22193 R004.1473;24216 R004.1501;24329 R004.1474;24761 R004.1515;25872 R004.1475;26602 R004.1502;26845 R004.1476;26075 R004.1522;26295 R004.1477;26989 R004.1503;27069 R004.1478;30490 R004.1516;30538 R004.1479;30981 R004.1504;31038 R004.1480;32135 R004.1535;32172 R004.1489;32595 R004.1509;32661 R004.1490;33093 R004.1519;33135 R004.1491;33204 R004.1510;33282 R004.1492;33313 R004.1524;33351 R004.1493;33417 R004.1511;33495 R004.1494;33561 R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06242 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-16284149) 67108864, degreeTerms% "06242 1;06243 -1;24692 -1;25168 -1;24911 -1;25377 -1;27477 -1;28327 -1;27841 -1;29019 -1;28438 -1;28548 -1;29088 -1;29220 -1;31380 -1;31426 -1;31736 -1;31790 -1;32135 -1;32172 -1;32595 -1;32661 -1;33093 -1;33135 -1;33204 -1;33282 -1;33313 -1;33351 -1;33417 -1;33495 -1;33561 -1;33639 -1;33717 -1;33808 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06243 R004.1464;24692 R004.1527;25168 R004.1481;24911 R004.1505;25377 R004.1482;27477 R004.1517;28327 R004.1483;27841 R004.1506;29019 R004.1484;28438 R004.1523;28548 R004.1485;29088 R004.1507;29220 R004.1486;31380 R004.1518;31426 R004.1487;31736 R004.1508;31790 R004.1488;32135 R004.1535;32172 R004.1489;32595 R004.1509;32661 R004.1490;33093 R004.1519;33135 R004.1491;33204 R004.1510;33282 R004.1492;33313 R004.1524;33351 R004.1493;33417 R004.1511;33495 R004.1494;33561 R004.1520;33639 R004.1495;33717 R004.1512;33808 R004.1496"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1681465) 67108864, degreeTerms% "02644 1;02646 -1;06255 -1;07839 -1;09629 -1;10639 -1;10299 -1;11221 -1;13504 -1;13997 -1;12552 -1;12969 -1;12890 -1;13731 -1;14660 -1;14865 -1;14788 -1;15078 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02646 P000.0000;06255 P000.0001;09629 P000.0002;07839 P000.0003;10639 P000.0004;12552 P000.0005;12890 P000.0006;12969 P000.0007;13731 P000.0008;10299 P000.0034;13504 P000.0010;11221 P000.0011;13997 P000.0012;14660 P000.0033;14788 P000.0014;14865 P000.0031;15078 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (462255) 67108864, degreeTerms% "02644 1;02653 -1;05655 -1;07839 -1;07657 -1;10639 -1;09999 -1;11221 -1;13069 -1;13997 -1;09716 -1;12969 -1;10539 -1;13731 -1;13527 -1;14865 -1;13902 -1;15078 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02653 P000.0000;05655 P000.0029;07657 P000.0026;09716 P000.0030;10539 P000.0028;07839 P000.0003;10639 P000.0004;12969 P000.0007;13731 P000.0008;09999 P000.0019;13069 P000.0020;13527 P000.0023;13902 P000.0024;11221 P000.0011;13997 P000.0012;14865 P000.0031;15078 P000.0016"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (234825) 33554432, degreeTerms% "02644 1;02658 -1;05549 -1;09629 -1;07657 -1;10639 -1;09815 -1;13504 -1;13069 -1;13997 -1;07757 -1;12890 -1;10539 -1;13731 -1;11090 -1;14788 -1;13902 -1;15078 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02658 P000.0000;05549 P000.0025;07657 P000.0026;07757 P000.0027;10539 P000.0028;09629 P000.0002;10639 P000.0004;12890 P000.0006;13731 P000.0008;09815 P000.0018;13069 P000.0020;11090 P000.0022;13902 P000.0024;13504 P000.0010;13997 P000.0012;14788 P000.0014;15078 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (149023) 33554432, degreeTerms% "02644 1;02645 -1;08255 -1;10299 -1;09999 -1;11221 -1;09815 -1;13504 -1;13069 -1;13997 -1;10367 -1;14660 -1;13527 -1;14865 -1;11090 -1;14788 -1;13902 -1;15078 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02645 P000.0000;08255 P000.0017;09815 P000.0018;09999 P000.0019;13069 P000.0020;10367 P000.0021;11090 P000.0022;13527 P000.0023;13902 P000.0024;10299 P000.0034;13504 P000.0010;11221 P000.0011;13997 P000.0012;14660 P000.0033;14788 P000.0014;14865 P000.0031;15078 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02644 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (406595) 33554432, degreeTerms% "02644 1;02649 -1;06370 -1;12552 -1;09716 -1;12969 -1;07757 -1;12890 -1;10539 -1;13731 -1;10367 -1;14660 -1;13527 -1;14865 -1;11090 -1;14788 -1;13902 -1;15078 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02649 P000.0000;06370 P000.0032;07757 P000.0027;09716 P000.0030;10539 P000.0028;12552 P000.0005;12890 P000.0006;12969 P000.0007;13731 P000.0008;10367 P000.0021;11090 P000.0022;13527 P000.0023;13902 P000.0024;14660 P000.0033;14788 P000.0014;14865 P000.0031;15078 P000.0016"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-512995) 8388608, degreeTerms% "06249 1;06255 -1;16556 -1;17327 -1;18638 -1;19614 -1;18713 -1;19734 -1;22962 -1;23337 -1;22197 -1;24331 -1;25871 -1;26848 -1;26296 -1;27072 -1;30539 -1;31039 -1;25170 -1;25379 -1;28330 -1;29022 -1;28551 -1;29223 -1;31427 -1;31791 -1;32173 -1;32662 -1;33136 -1;33283 -1;33352 -1;33496 -1;33640 -1;33809 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06255 R004.1464;16556 R004.1465;17327 R004.1466;18638 R004.1467;19614 R004.1468;18713 R004.1528;19734 R004.1470;22962 R004.1471;23337 R004.1472;22197 R004.1473;24331 R004.1474;25871 R004.1475;26848 R004.1476;26296 R004.1529;27072 R004.1478;30539 R004.1479;31039 R004.1480;25170 R004.1481;25379 R004.1482;28330 R004.1483;29022 R004.1484;28551 R004.1485;29223 R004.1486;31427 R004.1487;31791 R004.1488;32173 R004.1489;32662 R004.1490;33136 R004.1491;33283 R004.1492;33352 R004.1493;33496 R004.1494;33640 R004.1495;33809 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (243881) 33554432, degreeTerms% "06249 1;06254 -1;16962 -1;17327 -1;19441 -1;19614 -1;19512 -1;19734 -1;23247 -1;23337 -1;24219 -1;24331 -1;26605 -1;26848 -1;26992 -1;27072 -1;30982 -1;31039 -1;24919 -1;25379 -1;27851 -1;29022 -1;29091 -1;29223 -1;31737 -1;31791 -1;32596 -1;32662 -1;33205 -1;33283 -1;33418 -1;33496 -1;33718 -1;33809 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06254 R004.1464;16962 R004.1497;17327 R004.1466;19441 R004.1498;19614 R004.1468;19512 R004.1499;19734 R004.1470;23247 R004.1500;23337 R004.1472;24219 R004.1501;24331 R004.1474;26605 R004.1502;26848 R004.1476;26992 R004.1503;27072 R004.1478;30982 R004.1504;31039 R004.1480;24919 R004.1505;25379 R004.1482;27851 R004.1506;29022 R004.1484;29091 R004.1507;29223 R004.1486;31737 R004.1508;31791 R004.1488;32596 R004.1509;32662 R004.1490;33205 R004.1510;33283 R004.1492;33418 R004.1511;33496 R004.1494;33718 R004.1512;33809 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (901177) 67108864, degreeTerms% "06249 1;06253 -1;18021 -1;18638 -1;19441 -1;19614 -1;22715 -1;22962 -1;23247 -1;23337 -1;24758 -1;25871 -1;26605 -1;26848 -1;30491 -1;30539 -1;30982 -1;31039 -1;27476 -1;28330 -1;27851 -1;29022 -1;31381 -1;31427 -1;31737 -1;31791 -1;33094 -1;33136 -1;33205 -1;33283 -1;33562 -1;33640 -1;33718 -1;33809 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06253 R004.1464;18021 R004.1513;18638 R004.1467;19441 R004.1498;19614 R004.1468;22715 R004.1514;22962 R004.1471;23247 R004.1500;23337 R004.1472;24758 R004.1515;25871 R004.1475;26605 R004.1502;26848 R004.1476;30491 R004.1516;30539 R004.1479;30982 R004.1504;31039 R004.1480;27476 R004.1517;28330 R004.1483;27851 R004.1506;29022 R004.1484;31381 R004.1518;31427 R004.1487;31737 R004.1508;31791 R004.1488;33094 R004.1519;33136 R004.1491;33205 R004.1510;33283 R004.1492;33562 R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1734711) 67108864, degreeTerms% "06249 1;06252 -1;18435 -1;18713 -1;19512 -1;19734 -1;22715 -1;22962 -1;23247 -1;23337 -1;26074 -1;26296 -1;26992 -1;27072 -1;30491 -1;30539 -1;30982 -1;31039 -1;28441 -1;28551 -1;29091 -1;29223 -1;31381 -1;31427 -1;31737 -1;31791 -1;33314 -1;33352 -1;33418 -1;33496 -1;33562 -1;33640 -1;33718 -1;33809 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06252 R004.1464;18435 R004.1521;18713 R004.1528;19512 R004.1499;19734 R004.1470;22715 R004.1514;22962 R004.1471;23247 R004.1500;23337 R004.1472;26074 R004.1522;26296 R004.1529;26992 R004.1503;27072 R004.1478;30491 R004.1516;30539 R004.1479;30982 R004.1504;31039 R004.1480;28441 R004.1523;28551 R004.1485;29091 R004.1507;29223 R004.1486;31381 R004.1518;31427 R004.1487;31737 R004.1508;31791 R004.1488;33314 R004.1524;33352 R004.1493;33418 R004.1511;33496 R004.1494;33562 R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (99123) 33554432, degreeTerms% "06249 1;06251 -1;21812 -1;22197 -1;24219 -1;24331 -1;24758 -1;25871 -1;26605 -1;26848 -1;26074 -1;26296 -1;26992 -1;27072 -1;30491 -1;30539 -1;30982 -1;31039 -1;32136 -1;32173 -1;32596 -1;32662 -1;33094 -1;33136 -1;33205 -1;33283 -1;33314 -1;33352 -1;33418 -1;33496 -1;33562 -1;33640 -1;33718 -1;33809 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06251 R004.1464;21812 R004.1525;22197 R004.1473;24219 R004.1501;24331 R004.1474;24758 R004.1515;25871 R004.1475;26605 R004.1502;26848 R004.1476;26074 R004.1522;26296 R004.1529;26992 R004.1503;27072 R004.1478;30491 R004.1516;30539 R004.1479;30982 R004.1504;31039 R004.1480;32136 R004.1526;32173 R004.1489;32596 R004.1509;32662 R004.1490;33094 R004.1519;33136 R004.1491;33205 R004.1510;33283 R004.1492;33314 R004.1524;33352 R004.1493;33418 R004.1511;33496 R004.1494;33562 R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06249 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-890037) 33554432, degreeTerms% "06249 1;06250 -1;24704 -1;25170 -1;24919 -1;25379 -1;27476 -1;28330 -1;27851 -1;29022 -1;28441 -1;28551 -1;29091 -1;29223 -1;31381 -1;31427 -1;31737 -1;31791 -1;32136 -1;32173 -1;32596 -1;32662 -1;33094 -1;33136 -1;33205 -1;33283 -1;33314 -1;33352 -1;33418 -1;33496 -1;33562 -1;33640 -1;33718 -1;33809 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06250 R004.1464;24704 R004.1527;25170 R004.1481;24919 R004.1505;25379 R004.1482;27476 R004.1517;28330 R004.1483;27851 R004.1506;29022 R004.1484;28441 R004.1523;28551 R004.1485;29091 R004.1507;29223 R004.1486;31381 R004.1518;31427 R004.1487;31737 R004.1508;31791 R004.1488;32136 R004.1526;32173 R004.1489;32596 R004.1509;32662 R004.1490;33094 R004.1519;33136 R004.1491;33205 R004.1510;33283 R004.1492;33314 R004.1524;33352 R004.1493;33418 R004.1511;33496 R004.1494;33562 R004.1520;33640 R004.1495;33718 R004.1512;33809 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-64791) 67108864, degreeTerms% "02775 1;02777 -1;06262 -1;07846 -1;09711 -1;10723 -1;10313 -1;11234 -1;13572 -1;14010 -1;12520 -1;13008 -1;13007 -1;13823 -1;14652 -1;14873 -1;14870 -1;15123 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02777 P000.0000;06262 P000.0001;09711 P000.0002;07846 P000.0003;10723 P000.0004;12520 P000.0046;13007 P000.0006;13008 P000.0007;13823 P000.0008;10313 P000.0034;13572 P000.0010;11234 P000.0011;14010 P000.0012;14652 P000.0047;14870 P000.0014;14873 P000.0015;15123 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07120

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-266427) 16777216, degreeTerms% "02775 1;02781 -1;05683 -1;07846 -1;07709 -1;10723 -1;10048 -1;11234 -1;13128 -1;14010 -1;09709 -1;13008 -1;10721 -1;13823 -1;13567 -1;14873 -1;14007 -1;15123 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02781 P000.0000;05683 P000.0029;07709 P000.0026;09709 P000.0036;10721 P000.0028;07846 P000.0003;10723 P000.0004;13008 P000.0007;13823 P000.0008;10048 P000.0019;13128 P000.0020;13567 P000.0037;14007 P000.0024;11234 P000.0011;14010 P000.0012;14873 P000.0015;15123 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (590975) 33554432, degreeTerms% "02775 1;02782 -1;05682 -1;09711 -1;07709 -1;10723 -1;10046 -1;13572 -1;13128 -1;14010 -1;07843 -1;13007 -1;10721 -1;13823 -1;11231 -1;14870 -1;14007 -1;15123 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02782 P000.0035;05682 P000.0025;07709 P000.0026;07843 P000.0027;10721 P000.0028;09711 P000.0002;10723 P000.0004;13007 P000.0006;13823 P000.0008;10046 P000.0018;13128 P000.0020;11231 P000.0022;14007 P000.0024;13572 P000.0010;14010 P000.0012;14870 P000.0014;15123 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-311311) 67108864, degreeTerms% "02775 1;02776 -1;08334 -1;10313 -1;10048 -1;11234 -1;10046 -1;13572 -1;13128 -1;14010 -1;10309 -1;14652 -1;13567 -1;14873 -1;11231 -1;14870 -1;14007 -1;15123 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02776 P000.0000;08334 P000.0017;10046 P000.0018;10048 P000.0019;13128 P000.0020;10309 P000.0040;11231 P000.0022;13567 P000.0037;14007 P000.0024;10313 P000.0034;13572 P000.0010;11234 P000.0011;14010 P000.0012;14652 P000.0047;14870 P000.0014;14873 P000.0015;15123 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02775 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2284443) 67108864, degreeTerms% "02775 1;02778 -1;06258 -1;12520 -1;09709 -1;13008 -1;07843 -1;13007 -1;10721 -1;13823 -1;10309 -1;14652 -1;13567 -1;14873 -1;11231 -1;14870 -1;14007 -1;15123 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02778 P000.0000;06258 P000.0032;07843 P000.0027;09709 P000.0036;10721 P000.0028;12520 P000.0046;13007 P000.0006;13008 P000.0007;13823 P000.0008;10309 P000.0040;11231 P000.0022;13567 P000.0037;14007 P000.0024;14652 P000.0047;14870 P000.0014;14873 P000.0015;15123 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-331601) 16777216, degreeTerms% "06256 1;06262 -1;16557 -1;17328 -1;18642 -1;19624 -1;18715 -1;19736 -1;22974 -1;23339 -1;22181 -1;24333 -1;25875 -1;26860 -1;26282 -1;27073 -1;30540 -1;31040 -1;25171 -1;25386 -1;28339 -1;29030 -1;28560 -1;29233 -1;31428 -1;31792 -1;32174 -1;32663 -1;33137 -1;33284 -1;33353 -1;33497 -1;33641 -1;33810 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06262 R004.1464;16557 R004.1465;17328 R004.1466;18642 R004.1467;19624 R004.1468;18715 R004.1528;19736 R004.1470;22974 R004.1471;23339 R004.1472;22181 R004.1473;24333 R004.1474;25875 R004.1475;26860 R004.1476;26282 R004.1529;27073 R004.1478;30540 R004.1479;31040 R004.1480;25171 R004.1481;25386 R004.1482;28339 R004.1483;29030 R004.1484;28560 R004.1485;29233 R004.1486;31428 R004.1487;31792 R004.1488;32174 R004.1489;32663 R004.1490;33137 R004.1491;33284 R004.1492;33353 R004.1493;33497 R004.1494;33641 R004.1495;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1946831) 33554432, degreeTerms% "06256 1;06261 -1;16963 -1;17328 -1;19442 -1;19624 -1;19514 -1;19736 -1;23249 -1;23339 -1;24212 -1;24333 -1;26607 -1;26860 -1;26983 -1;27073 -1;30983 -1;31040 -1;24925 -1;25386 -1;27858 -1;29030 -1;29101 -1;29233 -1;31738 -1;31792 -1;32597 -1;32663 -1;33206 -1;33284 -1;33419 -1;33497 -1;33719 -1;33810 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06261 R004.1464;16963 R004.1497;17328 R004.1466;19442 R004.1498;19624 R004.1468;19514 R004.1499;19736 R004.1470;23249 R004.1500;23339 R004.1472;24212 R004.1536;24333 R004.1474;26607 R004.1502;26860 R004.1476;26983 R004.1530;27073 R004.1478;30983 R004.1504;31040 R004.1480;24925 R004.1505;25386 R004.1482;27858 R004.1506;29030 R004.1484;29101 R004.1507;29233 R004.1486;31738 R004.1531;31792 R004.1488;32597 R004.1509;32663 R004.1490;33206 R004.1510;33284 R004.1492;33419 R004.1511;33497 R004.1494;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1728019) 33554432, degreeTerms% "06256 1;06260 -1;18045 -1;18642 -1;19442 -1;19624 -1;22718 -1;22974 -1;23249 -1;23339 -1;24786 -1;25875 -1;26607 -1;26860 -1;30492 -1;30540 -1;30983 -1;31040 -1;27509 -1;28339 -1;27858 -1;29030 -1;31382 -1;31428 -1;31738 -1;31792 -1;33095 -1;33137 -1;33206 -1;33284 -1;33563 -1;33641 -1;33719 -1;33810 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06260 R004.1464;18045 R004.1513;18642 R004.1467;19442 R004.1498;19624 R004.1468;22718 R004.1514;22974 R004.1471;23249 R004.1500;23339 R004.1472;24786 R004.1515;25875 R004.1475;26607 R004.1502;26860 R004.1476;30492 R004.1516;30540 R004.1479;30983 R004.1504;31040 R004.1480;27509 R004.1517;28339 R004.1483;27858 R004.1506;29030 R004.1484;31382 R004.1532;31428 R004.1487;31738 R004.1531;31792 R004.1488;33095 R004.1519;33137 R004.1491;33206 R004.1510;33284 R004.1492;33563 R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1798569) 67108864, degreeTerms% "06256 1;06259 -1;18439 -1;18715 -1;19514 -1;19736 -1;22718 -1;22974 -1;23249 -1;23339 -1;26061 -1;26282 -1;26983 -1;27073 -1;30492 -1;30540 -1;30983 -1;31040 -1;28450 -1;28560 -1;29101 -1;29233 -1;31382 -1;31428 -1;31738 -1;31792 -1;33315 -1;33353 -1;33419 -1;33497 -1;33563 -1;33641 -1;33719 -1;33810 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06259 R004.1464;18439 R004.1521;18715 R004.1528;19514 R004.1499;19736 R004.1470;22718 R004.1514;22974 R004.1471;23249 R004.1500;23339 R004.1472;26061 R004.1522;26282 R004.1529;26983 R004.1530;27073 R004.1478;30492 R004.1516;30540 R004.1479;30983 R004.1504;31040 R004.1480;28450 R004.1523;28560 R004.1485;29101 R004.1507;29233 R004.1486;31382 R004.1532;31428 R004.1487;31738 R004.1531;31792 R004.1488;33315 R004.1524;33353 R004.1493;33419 R004.1511;33497 R004.1494;33563 R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-459785) 8388608, degreeTerms% "06256 1;06258 -1;21801 -1;22181 -1;24212 -1;24333 -1;24786 -1;25875 -1;26607 -1;26860 -1;26061 -1;26282 -1;26983 -1;27073 -1;30492 -1;30540 -1;30983 -1;31040 -1;32137 -1;32174 -1;32597 -1;32663 -1;33095 -1;33137 -1;33206 -1;33284 -1;33315 -1;33353 -1;33419 -1;33497 -1;33563 -1;33641 -1;33719 -1;33810 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06258 R004.1464;21801 R004.1525;22181 R004.1473;24212 R004.1536;24333 R004.1474;24786 R004.1515;25875 R004.1475;26607 R004.1502;26860 R004.1476;26061 R004.1522;26282 R004.1529;26983 R004.1530;27073 R004.1478;30492 R004.1516;30540 R004.1479;30983 R004.1504;31040 R004.1480;32137 R004.1535;32174 R004.1489;32597 R004.1509;32663 R004.1490;33095 R004.1519;33137 R004.1491;33206 R004.1510;33284 R004.1492;33315 R004.1524;33353 R004.1493;33419 R004.1511;33497 R004.1494;33563 R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06256 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-323327) 4194304, degreeTerms% "06256 1;06257 -1;24705 -1;25171 -1;24925 -1;25386 -1;27509 -1;28339 -1;27858 -1;29030 -1;28450 -1;28560 -1;29101 -1;29233 -1;31382 -1;31428 -1;31738 -1;31792 -1;32137 -1;32174 -1;32597 -1;32663 -1;33095 -1;33137 -1;33206 -1;33284 -1;33315 -1;33353 -1;33419 -1;33497 -1;33563 -1;33641 -1;33719 -1;33810 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06257 R004.1464;24705 R004.1527;25171 R004.1481;24925 R004.1505;25386 R004.1482;27509 R004.1517;28339 R004.1483;27858 R004.1506;29030 R004.1484;28450 R004.1523;28560 R004.1485;29101 R004.1507;29233 R004.1486;31382 R004.1532;31428 R004.1487;31738 R004.1531;31792 R004.1488;32137 R004.1535;32174 R004.1489;32597 R004.1509;32663 R004.1490;33095 R004.1519;33137 R004.1491;33206 R004.1510;33284 R004.1492;33315 R004.1524;33353 R004.1493;33419 R004.1511;33497 R004.1494;33563 R004.1520;33641 R004.1495;33719 R004.1512;33810 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3469295) 67108864, degreeTerms% "06263 1;06269 -1;16558 -1;17330 -1;18644 -1;19625 -1;18717 -1;19737 -1;22975 -1;23340 -1;22184 -1;24335 -1;25877 -1;26861 -1;26285 -1;27074 -1;30541 -1;31041 -1;25158 -1;25381 -1;28332 -1;29024 -1;28553 -1;29225 -1;31429 -1;31793 -1;32175 -1;32664 -1;33138 -1;33285 -1;33354 -1;33498 -1;33642 -1;33811 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06269 R004.1464;16558 R004.1465;17330 R004.1466;18644 R004.1467;19625 R004.1468;18717 R004.1528;19737 R004.1470;22975 R004.1471;23340 R004.1472;22184 R004.1473;24335 R004.1474;25877 R004.1475;26861 R004.1476;26285 R004.1529;27074 R004.1478;30541 R004.1479;31041 R004.1480;25158 R004.1481;25381 R004.1482;28332 R004.1483;29024 R004.1484;28553 R004.1485;29225 R004.1486;31429 R004.1487;31793 R004.1488;32175 R004.1489;32664 R004.1490;33138 R004.1491;33285 R004.1492;33354 R004.1493;33498 R004.1494;33642 R004.1495;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-120509) 67108864, degreeTerms% "06263 1;06268 -1;16964 -1;17330 -1;19443 -1;19625 -1;19515 -1;19737 -1;23250 -1;23340 -1;24214 -1;24335 -1;26608 -1;26861 -1;26985 -1;27074 -1;30984 -1;31041 -1;24922 -1;25381 -1;27854 -1;29024 -1;29093 -1;29225 -1;31739 -1;31793 -1;32598 -1;32664 -1;33207 -1;33285 -1;33420 -1;33498 -1;33720 -1;33811 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06268 R004.1464;16964 R004.1497;17330 R004.1466;19443 R004.1498;19625 R004.1468;19515 R004.1499;19737 R004.1470;23250 R004.1500;23340 R004.1472;24214 R004.1536;24335 R004.1474;26608 R004.1502;26861 R004.1476;26985 R004.1530;27074 R004.1478;30984 R004.1504;31041 R004.1480;24922 R004.1505;25381 R004.1482;27854 R004.1506;29024 R004.1484;29093 R004.1507;29225 R004.1486;31739 R004.1508;31793 R004.1488;32598 R004.1509;32664 R004.1490;33207 R004.1510;33285 R004.1492;33420 R004.1511;33498 R004.1494;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3138617) 67108864, degreeTerms% "06263 1;06267 -1;18046 -1;18644 -1;19443 -1;19625 -1;22719 -1;22975 -1;23250 -1;23340 -1;24789 -1;25877 -1;26608 -1;26861 -1;30493 -1;30541 -1;30984 -1;31041 -1;27506 -1;28332 -1;27854 -1;29024 -1;31383 -1;31429 -1;31739 -1;31793 -1;33096 -1;33138 -1;33207 -1;33285 -1;33564 -1;33642 -1;33720 -1;33811 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06267 R004.1464;18046 R004.1513;18644 R004.1467;19443 R004.1498;19625 R004.1468;22719 R004.1514;22975 R004.1471;23250 R004.1500;23340 R004.1472;24789 R004.1515;25877 R004.1475;26608 R004.1502;26861 R004.1476;30493 R004.1516;30541 R004.1479;30984 R004.1504;31041 R004.1480;27506 R004.1517;28332 R004.1483;27854 R004.1506;29024 R004.1484;31383 R004.1518;31429 R004.1487;31739 R004.1508;31793 R004.1488;33096 R004.1519;33138 R004.1491;33207 R004.1510;33285 R004.1492;33564 R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (692109) 67108864, degreeTerms% "06263 1;06266 -1;18440 -1;18717 -1;19515 -1;19737 -1;22719 -1;22975 -1;23250 -1;23340 -1;26063 -1;26285 -1;26985 -1;27074 -1;30493 -1;30541 -1;30984 -1;31041 -1;28443 -1;28553 -1;29093 -1;29225 -1;31383 -1;31429 -1;31739 -1;31793 -1;33316 -1;33354 -1;33420 -1;33498 -1;33564 -1;33642 -1;33720 -1;33811 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06266 R004.1464;18440 R004.1521;18717 R004.1528;19515 R004.1499;19737 R004.1470;22719 R004.1514;22975 R004.1471;23250 R004.1500;23340 R004.1472;26063 R004.1522;26285 R004.1529;26985 R004.1530;27074 R004.1478;30493 R004.1516;30541 R004.1479;30984 R004.1504;31041 R004.1480;28443 R004.1523;28553 R004.1485;29093 R004.1507;29225 R004.1486;31383 R004.1518;31429 R004.1487;31739 R004.1508;31793 R004.1488;33316 R004.1524;33354 R004.1493;33420 R004.1511;33498 R004.1494;33564 R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-406209) 8388608, degreeTerms% "06263 1;06265 -1;21803 -1;22184 -1;24214 -1;24335 -1;24789 -1;25877 -1;26608 -1;26861 -1;26063 -1;26285 -1;26985 -1;27074 -1;30493 -1;30541 -1;30984 -1;31041 -1;32138 -1;32175 -1;32598 -1;32664 -1;33096 -1;33138 -1;33207 -1;33285 -1;33316 -1;33354 -1;33420 -1;33498 -1;33564 -1;33642 -1;33720 -1;33811 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06265 R004.1464;21803 R004.1525;22184 R004.1473;24214 R004.1536;24335 R004.1474;24789 R004.1515;25877 R004.1475;26608 R004.1502;26861 R004.1476;26063 R004.1522;26285 R004.1529;26985 R004.1530;27074 R004.1478;30493 R004.1516;30541 R004.1479;30984 R004.1504;31041 R004.1480;32138 R004.1526;32175 R004.1489;32598 R004.1509;32664 R004.1490;33096 R004.1519;33138 R004.1491;33207 R004.1510;33285 R004.1492;33316 R004.1524;33354 R004.1493;33420 R004.1511;33498 R004.1494;33564 R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06263 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2863411) 33554432, degreeTerms% "06263 1;06264 -1;24698 -1;25158 -1;24922 -1;25381 -1;27506 -1;28332 -1;27854 -1;29024 -1;28443 -1;28553 -1;29093 -1;29225 -1;31383 -1;31429 -1;31739 -1;31793 -1;32138 -1;32175 -1;32598 -1;32664 -1;33096 -1;33138 -1;33207 -1;33285 -1;33316 -1;33354 -1;33420 -1;33498 -1;33564 -1;33642 -1;33720 -1;33811 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06264 R004.1464;24698 R004.1527;25158 R004.1481;24922 R004.1505;25381 R004.1482;27506 R004.1517;28332 R004.1483;27854 R004.1506;29024 R004.1484;28443 R004.1523;28553 R004.1485;29093 R004.1507;29225 R004.1486;31383 R004.1518;31429 R004.1487;31739 R004.1508;31793 R004.1488;32138 R004.1526;32175 R004.1489;32598 R004.1509;32664 R004.1490;33096 R004.1519;33138 R004.1491;33207 R004.1510;33285 R004.1492;33316 R004.1524;33354 R004.1493;33420 R004.1511;33498 R004.1494;33564 R004.1520;33642 R004.1495;33720 R004.1512;33811 R004.1496"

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

end EN.Certificate.ReplayDegreeRows.Rows07120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3551283) 67108864, degreeTerms% "02610 1;02612 -1;06276 -1;07741 -1;09656 -1;10471 -1;10346 -1;11154 -1;13496 -1;13872 -1;12537 -1;12865 -1;12864 -1;13658 -1;14676 -1;14770 -1;14767 -1;15066 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02612 P000.0000;06276 P000.0001;09656 P003.1154;07741 P000.0003;10471 P000.0004;12537 P000.0005;12864 P000.0006;12865 P000.0007;13658 P000.0008;10346 P000.0034;13496 P000.0045;11154 P000.0011;13872 P000.0012;14676 P003.1155;14767 P000.0014;14770 P000.0015;15066 P000.0016"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-516097) 67108864, degreeTerms% "02610 1;02616 -1;05536 -1;07741 -1;07646 -1;10471 -1;09901 -1;11154 -1;13048 -1;13872 -1;09655 -1;12865 -1;10469 -1;13658 -1;13492 -1;14770 -1;13868 -1;15066 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02616 P000.0000;05536 P000.0029;07646 P000.0026;09655 P000.0030;10469 P000.0028;07741 P000.0003;10471 P000.0004;12865 P000.0007;13658 P000.0008;09901 P000.0019;13048 P000.0020;13492 P000.0023;13868 P000.0024;11154 P000.0011;13872 P000.0012;14770 P000.0015;15066 P000.0016"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (349723) 33554432, degreeTerms% "02610 1;02617 -1;05535 -1;09656 -1;07646 -1;10471 -1;09899 -1;13496 -1;13048 -1;13872 -1;07738 -1;12864 -1;10469 -1;13658 -1;11150 -1;14767 -1;13868 -1;15066 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02617 P000.0035;05535 P000.0025;07646 P000.0026;07738 P000.0027;10469 P000.0028;09656 P003.1154;10471 P000.0004;12864 P000.0006;13658 P000.0008;09899 P000.0018;13048 P000.0020;11150 P000.0022;13868 P000.0024;13496 P000.0045;13872 P000.0012;14767 P000.0014;15066 P000.0016"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-940571) 67108864, degreeTerms% "02610 1;02611 -1;08310 -1;10346 -1;09901 -1;11154 -1;09899 -1;13496 -1;13048 -1;13872 -1;10342 -1;14676 -1;13492 -1;14770 -1;11150 -1;14767 -1;13868 -1;15066 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02611 P000.0000;08310 P000.0017;09899 P000.0018;09901 P000.0019;13048 P000.0020;10342 P000.0040;11150 P000.0022;13492 P000.0023;13868 P000.0024;10346 P000.0034;13496 P000.0045;11154 P000.0011;13872 P000.0012;14676 P003.1155;14767 P000.0014;14770 P000.0015;15066 P000.0016"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02610 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (180033) 67108864, degreeTerms% "02610 1;02613 -1;06272 -1;12537 -1;09655 -1;12865 -1;07738 -1;12864 -1;10469 -1;13658 -1;10342 -1;14676 -1;13492 -1;14770 -1;11150 -1;14767 -1;13868 -1;15066 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02613 P000.0000;06272 P000.0032;07738 P000.0027;09655 P000.0030;10469 P000.0028;12537 P000.0005;12864 P000.0006;12865 P000.0007;13658 P000.0008;10342 P000.0040;11150 P000.0022;13492 P000.0023;13868 P000.0024;14676 P003.1155;14767 P000.0014;14770 P000.0015;15066 P000.0016"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-13126281) 67108864, degreeTerms% "06270 1;06276 -1;16559 -1;17331 -1;18645 -1;19626 -1;18721 -1;19739 -1;22976 -1;23341 -1;22187 -1;24336 -1;25878 -1;26862 -1;26290 -1;27077 -1;30545 -1;31046 -1;25172 -1;25369 -1;28340 -1;29010 -1;28562 -1;29236 -1;31433 -1;31798 -1;32178 -1;32668 -1;33141 -1;33286 -1;33358 -1;33499 -1;33643 -1;33812 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06276 R004.1464;16559 R004.1465;17331 R004.1466;18645 R004.1467;19626 R004.1468;18721 R004.1528;19739 R004.1470;22976 R004.1471;23341 R004.1472;22187 R004.1473;24336 R004.1474;25878 R004.1475;26862 R004.1476;26290 R004.1529;27077 R004.1478;30545 R004.1479;31046 R004.1480;25172 R004.1481;25369 R004.1533;28340 R004.1483;29010 R004.1534;28562 R004.1485;29236 R004.1486;31433 R004.1487;31798 R004.1488;32178 R004.1489;32668 R004.1490;33141 R004.1491;33286 R004.1492;33358 R004.1493;33499 R004.1494;33643 R004.1495;33812 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-153081) 16777216, degreeTerms% "06270 1;06275 -1;16938 -1;17331 -1;19444 -1;19626 -1;19517 -1;19739 -1;23251 -1;23341 -1;24216 -1;24336 -1;26609 -1;26862 -1;26989 -1;27077 -1;30986 -1;31046 -1;24892 -1;25369 -1;27819 -1;29010 -1;29104 -1;29236 -1;31744 -1;31798 -1;32602 -1;32668 -1;33208 -1;33286 -1;33421 -1;33499 -1;33721 -1;33812 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06275 R004.1464;16938 R004.1497;17331 R004.1466;19444 R004.1498;19626 R004.1468;19517 R004.1499;19739 R004.1470;23251 R004.1500;23341 R004.1472;24216 R004.1536;24336 R004.1474;26609 R004.1502;26862 R004.1476;26989 R004.1530;27077 R004.1478;30986 R004.1504;31046 R004.1480;24892 R004.1505;25369 R004.1533;27819 R004.1506;29010 R004.1534;29104 R004.1507;29236 R004.1486;31744 R004.1531;31798 R004.1488;32602 R004.1509;32668 R004.1490;33208 R004.1510;33286 R004.1492;33421 R004.1511;33499 R004.1494;33721 R004.1512;33812 R004.1496"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3619633) 67108864, degreeTerms% "06270 1;06274 -1;18030 -1;18645 -1;19444 -1;19626 -1;22720 -1;22976 -1;23251 -1;23341 -1;24768 -1;25878 -1;26609 -1;26862 -1;30494 -1;30545 -1;30986 -1;31046 -1;27473 -1;28340 -1;27819 -1;29010 -1;31387 -1;31433 -1;31744 -1;31798 -1;33099 -1;33141 -1;33208 -1;33286 -1;33565 -1;33643 -1;33721 -1;33812 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06274 R004.1464;18030 R004.1513;18645 R004.1467;19444 R004.1498;19626 R004.1468;22720 R004.1514;22976 R004.1471;23251 R004.1500;23341 R004.1472;24768 R004.1515;25878 R004.1475;26609 R004.1502;26862 R004.1476;30494 R004.1516;30545 R004.1479;30986 R004.1504;31046 R004.1480;27473 R004.1517;28340 R004.1483;27819 R004.1506;29010 R004.1534;31387 R004.1532;31433 R004.1487;31744 R004.1531;31798 R004.1488;33099 R004.1519;33141 R004.1491;33208 R004.1510;33286 R004.1492;33565 R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2220521) 67108864, degreeTerms% "06270 1;06273 -1;18444 -1;18721 -1;19517 -1;19739 -1;22720 -1;22976 -1;23251 -1;23341 -1;26068 -1;26290 -1;26989 -1;27077 -1;30494 -1;30545 -1;30986 -1;31046 -1;28452 -1;28562 -1;29104 -1;29236 -1;31387 -1;31433 -1;31744 -1;31798 -1;33320 -1;33358 -1;33421 -1;33499 -1;33565 -1;33643 -1;33721 -1;33812 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06273 R004.1464;18444 R004.1521;18721 R004.1528;19517 R004.1499;19739 R004.1470;22720 R004.1514;22976 R004.1471;23251 R004.1500;23341 R004.1472;26068 R004.1522;26290 R004.1529;26989 R004.1530;27077 R004.1478;30494 R004.1516;30545 R004.1479;30986 R004.1504;31046 R004.1480;28452 R004.1523;28562 R004.1485;29104 R004.1507;29236 R004.1486;31387 R004.1532;31433 R004.1487;31744 R004.1531;31798 R004.1488;33320 R004.1524;33358 R004.1493;33421 R004.1511;33499 R004.1494;33565 R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2384415) 33554432, degreeTerms% "06270 1;06272 -1;21804 -1;22187 -1;24216 -1;24336 -1;24768 -1;25878 -1;26609 -1;26862 -1;26068 -1;26290 -1;26989 -1;27077 -1;30494 -1;30545 -1;30986 -1;31046 -1;32140 -1;32178 -1;32602 -1;32668 -1;33099 -1;33141 -1;33208 -1;33286 -1;33320 -1;33358 -1;33421 -1;33499 -1;33565 -1;33643 -1;33721 -1;33812 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06272 R004.1464;21804 R004.1525;22187 R004.1473;24216 R004.1536;24336 R004.1474;24768 R004.1515;25878 R004.1475;26609 R004.1502;26862 R004.1476;26068 R004.1522;26290 R004.1529;26989 R004.1530;27077 R004.1478;30494 R004.1516;30545 R004.1479;30986 R004.1504;31046 R004.1480;32140 R004.1535;32178 R004.1489;32602 R004.1509;32668 R004.1490;33099 R004.1519;33141 R004.1491;33208 R004.1510;33286 R004.1492;33320 R004.1524;33358 R004.1493;33421 R004.1511;33499 R004.1494;33565 R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06270 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2880359) 67108864, degreeTerms% "06270 1;06271 -1;24680 -1;25172 -1;24892 -1;25369 -1;27473 -1;28340 -1;27819 -1;29010 -1;28452 -1;28562 -1;29104 -1;29236 -1;31387 -1;31433 -1;31744 -1;31798 -1;32140 -1;32178 -1;32602 -1;32668 -1;33099 -1;33141 -1;33208 -1;33286 -1;33320 -1;33358 -1;33421 -1;33499 -1;33565 -1;33643 -1;33721 -1;33812 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06271 R004.1464;24680 R004.1527;25172 R004.1481;24892 R004.1505;25369 R004.1533;27473 R004.1517;28340 R004.1483;27819 R004.1506;29010 R004.1534;28452 R004.1523;28562 R004.1485;29104 R004.1507;29236 R004.1486;31387 R004.1532;31433 R004.1487;31744 R004.1531;31798 R004.1488;32140 R004.1535;32178 R004.1489;32602 R004.1509;32668 R004.1490;33099 R004.1519;33141 R004.1491;33208 R004.1510;33286 R004.1492;33320 R004.1524;33358 R004.1493;33421 R004.1511;33499 R004.1494;33565 R004.1520;33643 R004.1495;33721 R004.1512;33812 R004.1496"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4649319) 67108864, degreeTerms% "02757 1;02760 -1;06283 -1;07773 -1;09730 -1;10618 -1;10325 -1;11106 -1;13543 -1;13918 -1;12544 -1;12951 -1;12994 -1;13798 -1;14669 -1;14816 -1;14877 -1;15117 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02760 P000.0000;06283 P000.0032;07773 P000.0027;09730 P000.0036;10618 P000.0028;12544 P000.0046;12951 P000.0006;12994 P000.0007;13798 P000.0008;10325 P000.0040;11106 P000.0022;13543 P000.0023;13918 P000.0024;14669 P000.0044;14816 P000.0014;14877 P000.0015;15117 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-965985) 33554432, degreeTerms% "02757 1;02769 -1;05613 -1;07773 -1;07704 -1;10618 -1;09852 -1;11106 -1;13087 -1;13918 -1;09681 -1;12951 -1;10700 -1;13798 -1;13579 -1;14816 -1;14019 -1;15117 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02769 P000.0000;05613 P000.0025;07704 P000.0026;07773 P000.0027;10618 P000.0028;09681 P000.0002;10700 P000.0004;12951 P000.0006;13798 P000.0008;09852 P000.0018;13087 P000.0020;11106 P000.0022;13918 P000.0024;13579 P000.0010;14019 P000.0012;14816 P000.0014;15117 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-9909) 262144, degreeTerms% "02757 1;02764 -1;05675 -1;09730 -1;07704 -1;10618 -1;10004 -1;13543 -1;13087 -1;13918 -1;07856 -1;12994 -1;10700 -1;13798 -1;11237 -1;14877 -1;14019 -1;15117 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02764 P000.0000;05675 P000.0029;07704 P000.0026;09730 P000.0036;10618 P000.0028;07856 P000.0003;10700 P000.0004;12994 P000.0007;13798 P000.0008;10004 P000.0019;13087 P000.0020;13543 P000.0023;13918 P000.0024;11237 P000.0011;14019 P000.0012;14877 P000.0015;15117 P000.0016"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (2760269) 67108864, degreeTerms% "02757 1;02758 -1;08271 -1;10325 -1;09852 -1;11106 -1;10004 -1;13543 -1;13087 -1;13918 -1;10328 -1;14669 -1;13579 -1;14816 -1;11237 -1;14877 -1;14019 -1;15117 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02758 P000.0000;08271 P000.0017;09852 P000.0018;10004 P000.0019;13087 P000.0020;10325 P000.0040;11106 P000.0022;13543 P000.0023;13918 P000.0024;10328 P000.0034;13579 P000.0010;11237 P000.0011;14019 P000.0012;14669 P000.0044;14816 P000.0014;14877 P000.0015;15117 P000.0016"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02757 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1221459) 33554432, degreeTerms% "02757 1;02759 -1;06293 -1;12544 -1;09681 -1;12951 -1;07856 -1;12994 -1;10700 -1;13798 -1;10328 -1;14669 -1;13579 -1;14816 -1;11237 -1;14877 -1;14019 -1;15117 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02759 P000.0000;06293 P000.0001;09681 P000.0002;07856 P000.0003;10700 P000.0004;12544 P000.0046;12951 P000.0006;12994 P000.0007;13798 P000.0008;10328 P000.0034;13579 P000.0010;11237 P000.0011;14019 P000.0012;14669 P000.0044;14816 P000.0014;14877 P000.0015;15117 P000.0016"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-6172403) 67108864, degreeTerms% "06277 1;06283 -1;16560 -1;17332 -1;18648 -1;19628 -1;18718 -1;19738 -1;22977 -1;23342 -1;22188 -1;24339 -1;25882 -1;26865 -1;26286 -1;27076 -1;30546 -1;31047 -1;25173 -1;25383 -1;28341 -1;29026 -1;28561 -1;29235 -1;31434 -1;31799 -1;32179 -1;32669 -1;33142 -1;33287 -1;33357 -1;33500 -1;33644 -1;33813 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06283 R004.1464;16560 R004.1465;17332 R004.1466;18648 R004.1467;19628 R004.1468;18718 R004.1528;19738 R004.1470;22977 R004.1471;23342 R004.1472;22188 R004.1473;24339 R004.1474;25882 R004.1475;26865 R004.1476;26286 R004.1529;27076 R004.1478;30546 R004.1479;31047 R004.1480;25173 R004.1481;25383 R004.1533;28341 R004.1483;29026 R004.1534;28561 R004.1485;29235 R004.1486;31434 R004.1487;31799 R004.1488;32179 R004.1489;32669 R004.1490;33142 R004.1491;33287 R004.1492;33357 R004.1493;33500 R004.1494;33644 R004.1495;33813 R004.1496"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (171257) 33554432, degreeTerms% "06277 1;06282 -1;16945 -1;17332 -1;19445 -1;19628 -1;19516 -1;19738 -1;23252 -1;23342 -1;24217 -1;24339 -1;26612 -1;26865 -1;26986 -1;27076 -1;30987 -1;31047 -1;24907 -1;25383 -1;27836 -1;29026 -1;29103 -1;29235 -1;31745 -1;31799 -1;32603 -1;32669 -1;33209 -1;33287 -1;33422 -1;33500 -1;33722 -1;33813 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06282 R004.1464;16945 R004.1497;17332 R004.1466;19445 R004.1498;19628 R004.1468;19516 R004.1499;19738 R004.1470;23252 R004.1500;23342 R004.1472;24217 R004.1536;24339 R004.1474;26612 R004.1502;26865 R004.1476;26986 R004.1530;27076 R004.1478;30987 R004.1504;31047 R004.1480;24907 R004.1505;25383 R004.1533;27836 R004.1506;29026 R004.1534;29103 R004.1507;29235 R004.1486;31745 R004.1531;31799 R004.1488;32603 R004.1509;32669 R004.1490;33209 R004.1510;33287 R004.1492;33422 R004.1511;33500 R004.1494;33722 R004.1512;33813 R004.1496"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2976051) 67108864, degreeTerms% "06277 1;06281 -1;18048 -1;18648 -1;19445 -1;19628 -1;22721 -1;22977 -1;23252 -1;23342 -1;24790 -1;25882 -1;26612 -1;26865 -1;30495 -1;30546 -1;30987 -1;31047 -1;27503 -1;28341 -1;27836 -1;29026 -1;31388 -1;31434 -1;31745 -1;31799 -1;33100 -1;33142 -1;33209 -1;33287 -1;33566 -1;33644 -1;33722 -1;33813 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06281 R004.1464;18048 R004.1513;18648 R004.1467;19445 R004.1498;19628 R004.1468;22721 R004.1514;22977 R004.1471;23252 R004.1500;23342 R004.1472;24790 R004.1515;25882 R004.1475;26612 R004.1502;26865 R004.1476;30495 R004.1516;30546 R004.1479;30987 R004.1504;31047 R004.1480;27503 R004.1517;28341 R004.1483;27836 R004.1506;29026 R004.1534;31388 R004.1532;31434 R004.1487;31745 R004.1531;31799 R004.1488;33100 R004.1519;33142 R004.1491;33209 R004.1510;33287 R004.1492;33566 R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1224365) 16777216, degreeTerms% "06277 1;06280 -1;18441 -1;18718 -1;19516 -1;19738 -1;22721 -1;22977 -1;23252 -1;23342 -1;26064 -1;26286 -1;26986 -1;27076 -1;30495 -1;30546 -1;30987 -1;31047 -1;28451 -1;28561 -1;29103 -1;29235 -1;31388 -1;31434 -1;31745 -1;31799 -1;33319 -1;33357 -1;33422 -1;33500 -1;33566 -1;33644 -1;33722 -1;33813 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06280 R004.1464;18441 R004.1521;18718 R004.1528;19516 R004.1499;19738 R004.1470;22721 R004.1514;22977 R004.1471;23252 R004.1500;23342 R004.1472;26064 R004.1522;26286 R004.1529;26986 R004.1530;27076 R004.1478;30495 R004.1516;30546 R004.1479;30987 R004.1504;31047 R004.1480;28451 R004.1523;28561 R004.1485;29103 R004.1507;29235 R004.1486;31388 R004.1532;31434 R004.1487;31745 R004.1531;31799 R004.1488;33319 R004.1524;33357 R004.1493;33422 R004.1511;33500 R004.1494;33566 R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3754001) 67108864, degreeTerms% "06277 1;06279 -1;21805 -1;22188 -1;24217 -1;24339 -1;24790 -1;25882 -1;26612 -1;26865 -1;26064 -1;26286 -1;26986 -1;27076 -1;30495 -1;30546 -1;30987 -1;31047 -1;32141 -1;32179 -1;32603 -1;32669 -1;33100 -1;33142 -1;33209 -1;33287 -1;33319 -1;33357 -1;33422 -1;33500 -1;33566 -1;33644 -1;33722 -1;33813 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06279 R004.1464;21805 R004.1525;22188 R004.1473;24217 R004.1536;24339 R004.1474;24790 R004.1515;25882 R004.1475;26612 R004.1502;26865 R004.1476;26064 R004.1522;26286 R004.1529;26986 R004.1530;27076 R004.1478;30495 R004.1516;30546 R004.1479;30987 R004.1504;31047 R004.1480;32141 R004.1526;32179 R004.1489;32603 R004.1509;32669 R004.1490;33100 R004.1519;33142 R004.1491;33209 R004.1510;33287 R004.1492;33319 R004.1524;33357 R004.1493;33422 R004.1511;33500 R004.1494;33566 R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06277 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2610595) 67108864, degreeTerms% "06277 1;06278 -1;24687 -1;25173 -1;24907 -1;25383 -1;27503 -1;28341 -1;27836 -1;29026 -1;28451 -1;28561 -1;29103 -1;29235 -1;31388 -1;31434 -1;31745 -1;31799 -1;32141 -1;32179 -1;32603 -1;32669 -1;33100 -1;33142 -1;33209 -1;33287 -1;33319 -1;33357 -1;33422 -1;33500 -1;33566 -1;33644 -1;33722 -1;33813 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06278 R004.1464;24687 R004.1527;25173 R004.1481;24907 R004.1505;25383 R004.1533;27503 R004.1517;28341 R004.1483;27836 R004.1506;29026 R004.1534;28451 R004.1523;28561 R004.1485;29103 R004.1507;29235 R004.1486;31388 R004.1532;31434 R004.1487;31745 R004.1531;31799 R004.1488;32141 R004.1526;32179 R004.1489;32603 R004.1509;32669 R004.1490;33100 R004.1519;33142 R004.1491;33209 R004.1510;33287 R004.1492;33319 R004.1524;33357 R004.1493;33422 R004.1511;33500 R004.1494;33566 R004.1520;33644 R004.1495;33722 R004.1512;33813 R004.1496"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-302149) 67108864, degreeTerms% "02702 1;02705 -1;06290 -1;07806 -1;09723 -1;10576 -1;10353 -1;11187 -1;13577 -1;13950 -1;12526 -1;12912 -1;12975 -1;13765 -1;14662 -1;14848 -1;14863 -1;15098 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02705 P000.0000;06290 P000.0032;07806 P000.0027;09723 P000.0030;10576 P000.0028;12526 P000.0043;12912 P000.0006;12975 P000.0007;13765 P000.0008;10353 P000.0040;11187 P000.0022;13577 P000.0023;13950 P000.0024;14662 P000.0013;14848 P000.0014;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1386047) 33554432, degreeTerms% "02702 1;02714 -1;05578 -1;07806 -1;07675 -1;10576 -1;09943 -1;11187 -1;13119 -1;13950 -1;09641 -1;12912 -1;10651 -1;13765 -1;13473 -1;14848 -1;13979 -1;15098 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02714 P000.0000;05578 P000.0025;07675 P000.0026;07806 P000.0027;10576 P000.0028;09641 P000.0002;10651 P000.0004;12912 P000.0006;13765 P000.0008;09943 P000.0018;13119 P000.0020;11187 P000.0022;13950 P000.0024;13473 P000.0010;13979 P000.0012;14848 P000.0014;15098 P000.0016"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (293175) 67108864, degreeTerms% "02702 1;02709 -1;05661 -1;09723 -1;07675 -1;10576 -1;10039 -1;13577 -1;13119 -1;13950 -1;07830 -1;12975 -1;10651 -1;13765 -1;11210 -1;14863 -1;13979 -1;15098 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02709 P000.0000;05661 P000.0029;07675 P000.0026;09723 P000.0030;10576 P000.0028;07830 P000.0003;10651 P000.0004;12975 P000.0007;13765 P000.0008;10039 P000.0019;13119 P000.0020;13577 P000.0023;13950 P000.0024;11210 P000.0011;13979 P000.0012;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-888023) 33554432, degreeTerms% "02702 1;02703 -1;08329 -1;10353 -1;09943 -1;11187 -1;10039 -1;13577 -1;13119 -1;13950 -1;10283 -1;14662 -1;13473 -1;14848 -1;11210 -1;14863 -1;13979 -1;15098 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02703 P000.0000;08329 P000.0017;09943 P000.0018;10039 P000.0019;13119 P000.0020;10353 P000.0040;11187 P000.0022;13577 P000.0023;13950 P000.0024;10283 P000.0034;13473 P000.0010;11210 P000.0011;13979 P000.0012;14662 P000.0013;14848 P000.0014;14863 P000.0015;15098 P000.0016"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02702 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2371017) 67108864, degreeTerms% "02702 1;02704 -1;06216 -1;12526 -1;09641 -1;12912 -1;07830 -1;12975 -1;10651 -1;13765 -1;10283 -1;14662 -1;13473 -1;14848 -1;11210 -1;14863 -1;13979 -1;15098 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02704 P000.0000;06216 P000.0001;09641 P000.0002;07830 P000.0003;10651 P000.0004;12526 P000.0043;12912 P000.0006;12975 P000.0007;13765 P000.0008;10283 P000.0034;13473 P000.0010;11210 P000.0011;13979 P000.0012;14662 P000.0013;14848 P000.0014;14863 P000.0015;15098 P000.0016"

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
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5270583) 67108864, degreeTerms% "06284 1;06290 -1;16561 -1;17333 -1;18649 -1;19629 -1;18722 -1;19740 -1;22978 -1;23343 -1;22185 -1;24337 -1;25881 -1;26864 -1;26289 -1;27078 -1;30547 -1;31048 -1;25174 -1;25387 -1;28342 -1;29031 -1;28563 -1;29237 -1;31435 -1;31800 -1;32180 -1;32670 -1;33143 -1;33288 -1;33359 -1;33501 -1;33645 -1;33814 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06290 R004.1464;16561 R004.1465;17333 R004.1466;18649 R004.1467;19629 R004.1468;18722 R004.1528;19740 R004.1470;22978 R004.1471;23343 R004.1472;22185 R004.1473;24337 R004.1474;25881 R004.1475;26864 R004.1476;26289 R004.1529;27078 R004.1478;30547 R004.1479;31048 R004.1480;25174 R004.1481;25387 R004.1482;28342 R004.1483;29031 R004.1484;28563 R004.1485;29237 R004.1486;31435 R004.1487;31800 R004.1488;32180 R004.1489;32670 R004.1490;33143 R004.1491;33288 R004.1492;33359 R004.1493;33501 R004.1494;33645 R004.1495;33814 R004.1496"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1857949) 67108864, degreeTerms% "06284 1;06289 -1;16951 -1;17333 -1;19446 -1;19629 -1;19519 -1;19740 -1;23253 -1;23343 -1;24215 -1;24337 -1;26611 -1;26864 -1;26988 -1;27078 -1;30988 -1;31048 -1;24913 -1;25387 -1;27843 -1;29031 -1;29105 -1;29237 -1;31746 -1;31800 -1;32604 -1;32670 -1;33210 -1;33288 -1;33423 -1;33501 -1;33723 -1;33814 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06289 R004.1464;16951 R004.1497;17333 R004.1466;19446 R004.1498;19629 R004.1468;19519 R004.1499;19740 R004.1470;23253 R004.1500;23343 R004.1472;24215 R004.1536;24337 R004.1474;26611 R004.1502;26864 R004.1476;26988 R004.1530;27078 R004.1478;30988 R004.1504;31048 R004.1480;24913 R004.1505;25387 R004.1482;27843 R004.1506;29031 R004.1484;29105 R004.1507;29237 R004.1486;31746 R004.1531;31800 R004.1488;32604 R004.1509;32670 R004.1490;33210 R004.1510;33288 R004.1492;33423 R004.1511;33501 R004.1494;33723 R004.1512;33814 R004.1496"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-519545) 67108864, degreeTerms% "06284 1;06288 -1;18047 -1;18649 -1;19446 -1;19629 -1;22722 -1;22978 -1;23253 -1;23343 -1;24787 -1;25881 -1;26611 -1;26864 -1;30496 -1;30547 -1;30988 -1;31048 -1;27499 -1;28342 -1;27843 -1;29031 -1;31389 -1;31435 -1;31746 -1;31800 -1;33101 -1;33143 -1;33210 -1;33288 -1;33567 -1;33645 -1;33723 -1;33814 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06288 R004.1464;18047 R004.1513;18649 R004.1467;19446 R004.1498;19629 R004.1468;22722 R004.1514;22978 R004.1471;23253 R004.1500;23343 R004.1472;24787 R004.1515;25881 R004.1475;26611 R004.1502;26864 R004.1476;30496 R004.1516;30547 R004.1479;30988 R004.1504;31048 R004.1480;27499 R004.1517;28342 R004.1483;27843 R004.1506;29031 R004.1484;31389 R004.1532;31435 R004.1487;31746 R004.1531;31800 R004.1488;33101 R004.1519;33143 R004.1491;33210 R004.1510;33288 R004.1492;33567 R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (447575) 67108864, degreeTerms% "06284 1;06287 -1;18445 -1;18722 -1;19519 -1;19740 -1;22722 -1;22978 -1;23253 -1;23343 -1;26067 -1;26289 -1;26988 -1;27078 -1;30496 -1;30547 -1;30988 -1;31048 -1;28453 -1;28563 -1;29105 -1;29237 -1;31389 -1;31435 -1;31746 -1;31800 -1;33321 -1;33359 -1;33423 -1;33501 -1;33567 -1;33645 -1;33723 -1;33814 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06287 R004.1464;18445 R004.1521;18722 R004.1528;19519 R004.1499;19740 R004.1470;22722 R004.1514;22978 R004.1471;23253 R004.1500;23343 R004.1472;26067 R004.1522;26289 R004.1529;26988 R004.1530;27078 R004.1478;30496 R004.1516;30547 R004.1479;30988 R004.1504;31048 R004.1480;28453 R004.1523;28563 R004.1485;29105 R004.1507;29237 R004.1486;31389 R004.1532;31435 R004.1487;31746 R004.1531;31800 R004.1488;33321 R004.1524;33359 R004.1493;33423 R004.1511;33501 R004.1494;33567 R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨762, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06284 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2049215) 67108864, degreeTerms% "06284 1;06286 -1;21802 -1;22185 -1;24215 -1;24337 -1;24787 -1;25881 -1;26611 -1;26864 -1;26067 -1;26289 -1;26988 -1;27078 -1;30496 -1;30547 -1;30988 -1;31048 -1;32129 -1;32180 -1;32604 -1;32670 -1;33101 -1;33143 -1;33210 -1;33288 -1;33321 -1;33359 -1;33423 -1;33501 -1;33567 -1;33645 -1;33723 -1;33814 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06286 R004.1464;21802 R004.1537;22185 R004.1473;24215 R004.1536;24337 R004.1474;24787 R004.1515;25881 R004.1475;26611 R004.1502;26864 R004.1476;26067 R004.1522;26289 R004.1529;26988 R004.1530;27078 R004.1478;30496 R004.1516;30547 R004.1479;30988 R004.1504;31048 R004.1480;32129 R004.1535;32180 R004.1489;32604 R004.1509;32670 R004.1490;33101 R004.1519;33143 R004.1491;33210 R004.1510;33288 R004.1492;33321 R004.1524;33359 R004.1493;33423 R004.1511;33501 R004.1494;33567 R004.1520;33645 R004.1495;33723 R004.1512;33814 R004.1496"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00762.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07152
end
