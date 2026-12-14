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
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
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
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06466 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-123311) 4194304, degreeTerms% "06466 1;06467 -1;24747 -1;25211 -1;24973 -1;25410 -1;27746 -1;28390 -1;27915 -1;29059 -1;28490 -1;28611 -1;29150 -1;29294 -1;31420 -1;31486 -1;31783 -1;31861 -1;32221 -1;32287 -1;32720 -1;32798 -1;33173 -1;33251 -1;33844 -1;33899 -1;33386 -1;33464 -1;33945 -1;33996 -1;34077 -1;34168 -1;34259 -1;34364 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06467 R004.1546;24747 R005.1609;25211 R004.1563;24973 R004.1587;25410 R004.1564;27746 R004.1599;28390 R004.1565;27915 R004.1588;29059 R004.1566;28490 R005.1605;28611 R004.1567;29150 R004.1589;29294 R004.1568;31420 R005.1600;31486 R005.1616;31783 R004.1590;31861 R005.1617;32221 R005.1608;32287 R004.1571;32720 R004.1591;32798 R004.1572;33173 R005.1601;33251 R004.1573;33844 R004.1592;33899 R004.1574;33386 R005.1606;33464 R004.1575;33945 R004.1593;33996 R004.1576;34077 R005.1602;34168 R004.1577;34259 R004.1594;34364 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-458199) 33554432, degreeTerms% "06473 1;06479 -1;16589 -1;17362 -1;18682 -1;19674 -1;18749 -1;19771 -1;23024 -1;23382 -1;22292 -1;24375 -1;25924 -1;26920 -1;26347 -1;27143 -1;30599 -1;31110 -1;25202 -1;25409 -1;28389 -1;29058 -1;28610 -1;29293 -1;31486 -1;31861 -1;32288 -1;32799 -1;33252 -1;33900 -1;33465 -1;33997 -1;34169 -1;34365 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06479 R004.1546;16589 R004.1547;17362 R004.1548;18682 R005.1614;19674 R004.1550;18749 R004.1551;19771 R004.1552;23024 R004.1553;23382 R004.1554;22292 R004.1555;24375 R004.1556;25924 R005.1615;26920 R004.1558;26347 R004.1559;27143 R004.1560;30599 R004.1561;31110 R004.1562;25202 R004.1563;25409 R004.1564;28389 R004.1565;29058 R004.1566;28610 R004.1567;29293 R004.1568;31486 R004.1569;31861 R004.1570;32288 R004.1571;32799 R004.1572;33252 R004.1573;33900 R004.1574;33465 R004.1575;33997 R004.1576;34169 R004.1577;34365 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-746511) 33554432, degreeTerms% "06473 1;06478 -1;17006 -1;17362 -1;19476 -1;19674 -1;19562 -1;19771 -1;23291 -1;23382 -1;24245 -1;24375 -1;26665 -1;26920 -1;27023 -1;27143 -1;31031 -1;31110 -1;24972 -1;25409 -1;27914 -1;29058 -1;29149 -1;29293 -1;31782 -1;31861 -1;32721 -1;32799 -1;33845 -1;33900 -1;33946 -1;33997 -1;34260 -1;34365 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06478 R004.1546;17006 R004.1579;17362 R004.1548;19476 R004.1580;19674 R004.1550;19562 R004.1581;19771 R004.1552;23291 R004.1582;23382 R004.1554;24245 R004.1583;24375 R004.1556;26665 R004.1584;26920 R004.1558;27023 R005.1610;27143 R004.1560;31031 R004.1586;31110 R004.1562;24972 R004.1587;25409 R004.1564;27914 R004.1588;29058 R004.1566;29149 R004.1589;29293 R004.1568;31782 R004.1590;31861 R004.1570;32721 R004.1591;32799 R004.1572;33845 R004.1592;33900 R004.1574;33946 R004.1593;33997 R004.1576;34260 R004.1594;34365 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1358709) 67108864, degreeTerms% "06473 1;06477 -1;18409 -1;18682 -1;19476 -1;19674 -1;22766 -1;23024 -1;23291 -1;23382 -1;25786 -1;25924 -1;26665 -1;26920 -1;30532 -1;30599 -1;31031 -1;31110 -1;27745 -1;28389 -1;27914 -1;29058 -1;31419 -1;31486 -1;31782 -1;31861 -1;33174 -1;33252 -1;33845 -1;33900 -1;34078 -1;34169 -1;34260 -1;34365 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06477 R004.1546;18409 R004.1595;18682 R005.1614;19476 R004.1580;19674 R004.1550;22766 R004.1596;23024 R004.1553;23291 R004.1582;23382 R004.1554;25786 R004.1597;25924 R005.1615;26665 R004.1584;26920 R004.1558;30532 R004.1598;30599 R004.1561;31031 R004.1586;31110 R004.1562;27745 R004.1599;28389 R004.1565;27914 R004.1588;29058 R004.1566;31419 R005.1600;31486 R004.1569;31782 R004.1590;31861 R004.1570;33174 R005.1601;33252 R004.1573;33845 R004.1592;33900 R004.1574;34078 R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-755223) 67108864, degreeTerms% "06473 1;06476 -1;18523 -1;18749 -1;19562 -1;19771 -1;22766 -1;23024 -1;23291 -1;23382 -1;26181 -1;26347 -1;27023 -1;27143 -1;30532 -1;30599 -1;31031 -1;31110 -1;28489 -1;28610 -1;29149 -1;29293 -1;31419 -1;31486 -1;31782 -1;31861 -1;33387 -1;33465 -1;33946 -1;33997 -1;34078 -1;34169 -1;34260 -1;34365 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06476 R004.1546;18523 R005.1603;18749 R004.1551;19562 R004.1581;19771 R004.1552;22766 R004.1596;23024 R004.1553;23291 R004.1582;23382 R004.1554;26181 R005.1604;26347 R004.1559;27023 R005.1610;27143 R004.1560;30532 R004.1598;30599 R004.1561;31031 R004.1586;31110 R004.1562;28489 R005.1605;28610 R004.1567;29149 R004.1589;29293 R004.1568;31419 R005.1600;31486 R004.1569;31782 R004.1590;31861 R004.1570;33387 R005.1606;33465 R004.1575;33946 R004.1593;33997 R004.1576;34078 R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1454423) 33554432, degreeTerms% "06473 1;06475 -1;21876 -1;22292 -1;24245 -1;24375 -1;25786 -1;25924 -1;26665 -1;26920 -1;26181 -1;26347 -1;27023 -1;27143 -1;30532 -1;30599 -1;31031 -1;31110 -1;32222 -1;32288 -1;32721 -1;32799 -1;33174 -1;33252 -1;33845 -1;33900 -1;33387 -1;33465 -1;33946 -1;33997 -1;34078 -1;34169 -1;34260 -1;34365 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06475 R004.1546;21876 R005.1607;22292 R004.1555;24245 R004.1583;24375 R004.1556;25786 R004.1597;25924 R005.1615;26665 R004.1584;26920 R004.1558;26181 R005.1604;26347 R004.1559;27023 R005.1610;27143 R004.1560;30532 R004.1598;30599 R004.1561;31031 R004.1586;31110 R004.1562;32222 R005.1608;32288 R004.1571;32721 R004.1591;32799 R004.1572;33174 R005.1601;33252 R004.1573;33845 R004.1592;33900 R004.1574;33387 R005.1606;33465 R004.1575;33946 R004.1593;33997 R004.1576;34078 R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06473 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-230843) 67108864, degreeTerms% "06473 1;06474 -1;24742 -1;25202 -1;24972 -1;25409 -1;27745 -1;28389 -1;27914 -1;29058 -1;28489 -1;28610 -1;29149 -1;29293 -1;31419 -1;31486 -1;31782 -1;31861 -1;32222 -1;32288 -1;32721 -1;32799 -1;33174 -1;33252 -1;33845 -1;33900 -1;33387 -1;33465 -1;33946 -1;33997 -1;34078 -1;34169 -1;34260 -1;34365 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06474 R004.1546;24742 R005.1609;25202 R004.1563;24972 R004.1587;25409 R004.1564;27745 R004.1599;28389 R004.1565;27914 R004.1588;29058 R004.1566;28489 R005.1605;28610 R004.1567;29149 R004.1589;29293 R004.1568;31419 R005.1600;31486 R004.1569;31782 R004.1590;31861 R004.1570;32222 R005.1608;32288 R004.1571;32721 R004.1591;32799 R004.1572;33174 R005.1601;33252 R004.1573;33845 R004.1592;33900 R004.1574;33387 R005.1606;33465 R004.1575;33946 R004.1593;33997 R004.1576;34078 R005.1602;34169 R004.1577;34260 R004.1594;34365 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-703465) 67108864, degreeTerms% "02867 1;02870 -1;06486 -1;07934 -1;10224 -1;10763 -1;10508 -1;11365 -1;13686 -1;14134 -1;12618 -1;13167 -1;13632 -1;14080 -1;14799 -1;14999 -1;15179 -1;15341 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02870 P000.0048;06486 P000.0073;07934 P000.0051;10224 P000.0087;10763 P000.0052;12618 P000.0074;13167 P000.0055;13632 P000.0088;14080 P000.0056;10508 P000.0075;11365 P000.0059;13686 P000.0070;14134 P000.0060;14799 P000.0076;14999 P000.0063;15179 P000.0072;15341 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-194847) 33554432, degreeTerms% "02867 1;02879 -1;05723 -1;07934 -1;07895 -1;10763 -1;10129 -1;11365 -1;13212 -1;14134 -1;10087 -1;13167 -1;11284 -1;14080 -1;14617 -1;14999 -1;14922 -1;15341 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02879 P000.0048;05723 P000.0049;07895 P000.0050;07934 P000.0051;10763 P000.0052;10087 P000.0053;11284 P000.0054;13167 P000.0055;14080 P000.0056;10129 P000.0057;13212 P000.0058;11365 P000.0059;14134 P000.0060;14617 P000.0081;14922 P000.0062;14999 P000.0063;15341 P000.0064"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1581) 524288, degreeTerms% "02867 1;02874 -1;06414 -1;10224 -1;07895 -1;10763 -1;12653 -1;13686 -1;13212 -1;14134 -1;10421 -1;13632 -1;11284 -1;14080 -1;14703 -1;15179 -1;14922 -1;15341 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02874 P000.0048;06414 P000.0065;07895 P000.0050;10224 P000.0087;10763 P000.0052;10421 P000.0067;11284 P000.0054;13632 P000.0088;14080 P000.0056;12653 P000.0089;13212 P000.0058;13686 P000.0070;14134 P000.0060;14703 P000.0090;14922 P000.0062;15179 P000.0072;15341 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-710181) 67108864, degreeTerms% "02867 1;02868 -1;08856 -1;10508 -1;10129 -1;11365 -1;12653 -1;13686 -1;13212 -1;14134 -1;13613 -1;14799 -1;14617 -1;14999 -1;14703 -1;15179 -1;14922 -1;15341 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02868 P000.0048;08856 P000.0079;10129 P000.0057;12653 P000.0089;13212 P000.0058;10508 P000.0075;11365 P000.0059;13686 P000.0070;14134 P000.0060;13613 P000.0078;14617 P000.0081;14703 P000.0090;14922 P000.0062;14799 P000.0076;14999 P000.0063;15179 P000.0072;15341 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02867 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-527743) 67108864, degreeTerms% "02867 1;02869 -1;08827 -1;12618 -1;10087 -1;13167 -1;10421 -1;13632 -1;11284 -1;14080 -1;13613 -1;14799 -1;14617 -1;14999 -1;14703 -1;15179 -1;14922 -1;15341 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02869 P000.0048;08827 P000.0077;10087 P000.0053;10421 P000.0067;11284 P000.0054;12618 P000.0074;13167 P000.0055;13632 P000.0088;14080 P000.0056;13613 P000.0078;14617 P000.0081;14703 P000.0090;14922 P000.0062;14799 P000.0076;14999 P000.0063;15179 P000.0072;15341 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-103401) 33554432, degreeTerms% "06480 1;06486 -1;16590 -1;17363 -1;18683 -1;19675 -1;18751 -1;19773 -1;23025 -1;23383 -1;22295 -1;24376 -1;25925 -1;26921 -1;26350 -1;27146 -1;30600 -1;31112 -1;25212 -1;25402 -1;28391 -1;29050 -1;28613 -1;29297 -1;31487 -1;31863 -1;32291 -1;32803 -1;33256 -1;33904 -1;33470 -1;34002 -1;34170 -1;34366 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06486 R004.1546;16590 R004.1547;17363 R004.1548;18683 R005.1614;19675 R004.1550;18751 R004.1551;19773 R004.1552;23025 R004.1553;23383 R004.1554;22295 R004.1555;24376 R004.1556;25925 R005.1615;26921 R004.1558;26350 R004.1559;27146 R004.1560;30600 R004.1561;31112 R004.1562;25212 R004.1563;25402 R005.1612;28391 R004.1565;29050 R005.1613;28613 R004.1567;29297 R004.1568;31487 R004.1569;31863 R004.1570;32291 R004.1571;32803 R004.1572;33256 R004.1573;33904 R004.1574;33470 R004.1575;34002 R004.1576;34170 R004.1577;34366 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-576331) 67108864, degreeTerms% "06480 1;06485 -1;16982 -1;17363 -1;19477 -1;19675 -1;19564 -1;19773 -1;23292 -1;23383 -1;24246 -1;24376 -1;26666 -1;26921 -1;27026 -1;27146 -1;31033 -1;31112 -1;24945 -1;25402 -1;27883 -1;29050 -1;29153 -1;29297 -1;31785 -1;31863 -1;32725 -1;32803 -1;33849 -1;33904 -1;33951 -1;34002 -1;34261 -1;34366 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06485 R004.1546;16982 R004.1579;17363 R004.1548;19477 R004.1580;19675 R004.1550;19564 R004.1581;19773 R004.1552;23292 R004.1582;23383 R004.1554;24246 R004.1583;24376 R004.1556;26666 R004.1584;26921 R004.1558;27026 R005.1610;27146 R004.1560;31033 R004.1586;31112 R004.1562;24945 R004.1587;25402 R005.1612;27883 R004.1588;29050 R005.1613;29153 R004.1589;29297 R004.1568;31785 R004.1590;31863 R004.1570;32725 R004.1591;32803 R004.1572;33849 R004.1592;33904 R004.1574;33951 R004.1593;34002 R004.1576;34261 R004.1594;34366 R004.1578"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (294073) 67108864, degreeTerms% "06480 1;06484 -1;18407 -1;18683 -1;19477 -1;19675 -1;22767 -1;23025 -1;23292 -1;23383 -1;25787 -1;25925 -1;26666 -1;26921 -1;30533 -1;30600 -1;31033 -1;31112 -1;27730 -1;28391 -1;27883 -1;29050 -1;31421 -1;31487 -1;31785 -1;31863 -1;33178 -1;33256 -1;33849 -1;33904 -1;34079 -1;34170 -1;34261 -1;34366 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06484 R004.1546;18407 R005.1618;18683 R005.1614;19477 R004.1580;19675 R004.1550;22767 R004.1596;23025 R004.1553;23292 R004.1582;23383 R004.1554;25787 R004.1597;25925 R005.1615;26666 R004.1584;26921 R004.1558;30533 R004.1598;30600 R004.1561;31033 R004.1586;31112 R004.1562;27730 R005.1619;28391 R004.1565;27883 R004.1588;29050 R005.1613;31421 R005.1600;31487 R004.1569;31785 R004.1590;31863 R004.1570;33178 R005.1601;33256 R004.1573;33849 R004.1592;33904 R004.1574;34079 R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (436407) 67108864, degreeTerms% "06480 1;06483 -1;18527 -1;18751 -1;19564 -1;19773 -1;22767 -1;23025 -1;23292 -1;23383 -1;26186 -1;26350 -1;27026 -1;27146 -1;30533 -1;30600 -1;31033 -1;31112 -1;28492 -1;28613 -1;29153 -1;29297 -1;31421 -1;31487 -1;31785 -1;31863 -1;33392 -1;33470 -1;33951 -1;34002 -1;34079 -1;34170 -1;34261 -1;34366 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06483 R004.1546;18527 R005.1603;18751 R004.1551;19564 R004.1581;19773 R004.1552;22767 R004.1596;23025 R004.1553;23292 R004.1582;23383 R004.1554;26186 R005.1604;26350 R004.1559;27026 R005.1610;27146 R004.1560;30533 R004.1598;30600 R004.1561;31033 R004.1586;31112 R004.1562;28492 R005.1605;28613 R004.1567;29153 R004.1589;29297 R004.1568;31421 R005.1600;31487 R004.1569;31785 R004.1590;31863 R004.1570;33392 R005.1606;33470 R004.1575;33951 R004.1593;34002 R004.1576;34079 R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-76533) 67108864, degreeTerms% "06480 1;06482 -1;21879 -1;22295 -1;24246 -1;24376 -1;25787 -1;25925 -1;26666 -1;26921 -1;26186 -1;26350 -1;27026 -1;27146 -1;30533 -1;30600 -1;31033 -1;31112 -1;32225 -1;32291 -1;32725 -1;32803 -1;33178 -1;33256 -1;33849 -1;33904 -1;33392 -1;33470 -1;33951 -1;34002 -1;34079 -1;34170 -1;34261 -1;34366 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06482 R004.1546;21879 R005.1607;22295 R004.1555;24246 R004.1583;24376 R004.1556;25787 R004.1597;25925 R005.1615;26666 R004.1584;26921 R004.1558;26186 R005.1604;26350 R004.1559;27026 R005.1610;27146 R004.1560;30533 R004.1598;30600 R004.1561;31033 R004.1586;31112 R004.1562;32225 R005.1608;32291 R004.1571;32725 R004.1591;32803 R004.1572;33178 R005.1601;33256 R004.1573;33849 R004.1592;33904 R004.1574;33392 R005.1606;33470 R004.1575;33951 R004.1593;34002 R004.1576;34079 R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06480 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (24743) 8388608, degreeTerms% "06480 1;06481 -1;24724 -1;25212 -1;24945 -1;25402 -1;27730 -1;28391 -1;27883 -1;29050 -1;28492 -1;28613 -1;29153 -1;29297 -1;31421 -1;31487 -1;31785 -1;31863 -1;32225 -1;32291 -1;32725 -1;32803 -1;33178 -1;33256 -1;33849 -1;33904 -1;33392 -1;33470 -1;33951 -1;34002 -1;34079 -1;34170 -1;34261 -1;34366 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06481 R004.1546;24724 R005.1609;25212 R004.1563;24945 R004.1587;25402 R005.1612;27730 R005.1619;28391 R004.1565;27883 R004.1588;29050 R005.1613;28492 R005.1605;28613 R004.1567;29153 R004.1589;29297 R004.1568;31421 R005.1600;31487 R004.1569;31785 R004.1590;31863 R004.1570;32225 R005.1608;32291 R004.1571;32725 R004.1591;32803 R004.1572;33178 R005.1601;33256 R004.1573;33849 R004.1592;33904 R004.1574;33392 R005.1606;33470 R004.1575;33951 R004.1593;34002 R004.1576;34079 R005.1602;34170 R004.1577;34261 R004.1594;34366 R004.1578"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-698855) 33554432, degreeTerms% "02968 1;02972 -1;06493 -1;07966 -1;10246 -1;10842 -1;10501 -1;11325 -1;13693 -1;14188 -1;12702 -1;13297 -1;13698 -1;14219 -1;14750 -1;14986 -1;15223 -1;15385 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02972 P000.0048;06493 P000.0065;07966 P000.0050;10246 P000.0093;10842 P000.0052;10501 P000.0067;11325 P000.0054;13693 P000.0088;14188 P000.0056;12702 P000.0089;13297 P000.0058;13698 P000.0094;14219 P000.0060;14750 P000.0071;14986 P000.0062;15223 P000.0072;15385 P000.0064"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (292799) 67108864, degreeTerms% "02968 1;02977 -1;05764 -1;07966 -1;07998 -1;10842 -1;10102 -1;11325 -1;13258 -1;14188 -1;10167 -1;13297 -1;11404 -1;14219 -1;14631 -1;14986 -1;15028 -1;15385 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02977 P000.0048;05764 P000.0049;07966 P000.0050;07998 P000.0051;10842 P000.0052;10102 P000.0091;11325 P000.0054;13258 P000.0055;14188 P000.0056;10167 P000.0083;13297 P000.0058;11404 P000.0059;14219 P000.0060;14631 P000.0084;14986 P000.0062;15028 P000.0082;15385 P000.0064"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1833407) 33554432, degreeTerms% "02968 1;02971 -1;06498 -1;10246 -1;07998 -1;10842 -1;12687 -1;13693 -1;13258 -1;14188 -1;10512 -1;13698 -1;11404 -1;14219 -1;14834 -1;15223 -1;15028 -1;15385 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02971 P000.0048;06498 P000.0073;07998 P000.0051;10246 P000.0093;10842 P000.0052;12687 P000.0095;13258 P000.0055;13693 P000.0088;14188 P000.0056;10512 P000.0075;11404 P000.0059;13698 P000.0094;14219 P000.0060;14834 P000.0096;15028 P000.0082;15223 P000.0072;15385 P000.0064"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (152459) 67108864, degreeTerms% "02968 1;02970 -1;08702 -1;10501 -1;10102 -1;11325 -1;12687 -1;13693 -1;13258 -1;14188 -1;13515 -1;14750 -1;14631 -1;14986 -1;14834 -1;15223 -1;15028 -1;15385 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02970 P000.0048;08702 P000.0077;10102 P000.0091;10501 P000.0067;11325 P000.0054;12687 P000.0095;13258 P000.0055;13693 P000.0088;14188 P000.0056;13515 P000.0078;14631 P000.0084;14750 P000.0071;14986 P000.0062;14834 P000.0096;15028 P000.0082;15223 P000.0072;15385 P000.0064"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02968 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-607729) 67108864, degreeTerms% "02968 1;02969 -1;08876 -1;12702 -1;10167 -1;13297 -1;10512 -1;13698 -1;11404 -1;14219 -1;13515 -1;14750 -1;14631 -1;14986 -1;14834 -1;15223 -1;15028 -1;15385 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02969 P000.0048;08876 P000.0079;10167 P000.0083;12702 P000.0089;13297 P000.0058;10512 P000.0075;11404 P000.0059;13698 P000.0094;14219 P000.0060;13515 P000.0078;14631 P000.0084;14750 P000.0071;14986 P000.0062;14834 P000.0096;15028 P000.0082;15223 P000.0072;15385 P000.0064"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-767131) 33554432, degreeTerms% "06487 1;06493 -1;16591 -1;17364 -1;18686 -1;19677 -1;18750 -1;19772 -1;23026 -1;23385 -1;22296 -1;24378 -1;25929 -1;26924 -1;26348 -1;27145 -1;30601 -1;31113 -1;25213 -1;25412 -1;28392 -1;29061 -1;28612 -1;29296 -1;31488 -1;31864 -1;32292 -1;32804 -1;33257 -1;33905 -1;33469 -1;34001 -1;34171 -1;34367 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06493 R004.1546;16591 R004.1547;17364 R004.1548;18686 R005.1614;19677 R004.1550;18750 R004.1551;19772 R004.1552;23026 R004.1553;23385 R004.1554;22296 R004.1555;24378 R004.1556;25929 R005.1615;26924 R004.1558;26348 R004.1559;27145 R004.1560;30601 R004.1561;31113 R004.1562;25213 R004.1563;25412 R004.1564;28392 R004.1565;29061 R004.1566;28612 R004.1567;29296 R004.1568;31488 R004.1569;31864 R004.1570;32292 R004.1571;32804 R004.1572;33257 R004.1573;33905 R004.1574;33469 R004.1575;34001 R004.1576;34171 R004.1577;34367 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3417603) 67108864, degreeTerms% "06487 1;06492 -1;16989 -1;17364 -1;19478 -1;19677 -1;19563 -1;19772 -1;23293 -1;23385 -1;24249 -1;24378 -1;26669 -1;26924 -1;27025 -1;27145 -1;31034 -1;31113 -1;24960 -1;25412 -1;27900 -1;29061 -1;29152 -1;29296 -1;31786 -1;31864 -1;32726 -1;32804 -1;33850 -1;33905 -1;33950 -1;34001 -1;34262 -1;34367 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06492 R004.1546;16989 R004.1579;17364 R004.1548;19478 R004.1580;19677 R004.1550;19563 R004.1581;19772 R004.1552;23293 R004.1582;23385 R004.1554;24249 R004.1583;24378 R004.1556;26669 R004.1584;26924 R004.1558;27025 R005.1610;27145 R004.1560;31034 R004.1586;31113 R004.1562;24960 R004.1587;25412 R004.1564;27900 R004.1588;29061 R004.1566;29152 R004.1589;29296 R004.1568;31786 R004.1590;31864 R004.1570;32726 R004.1591;32804 R004.1572;33850 R004.1592;33905 R004.1574;33950 R004.1593;34001 R004.1576;34262 R004.1594;34367 R004.1578"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-879421) 67108864, degreeTerms% "06487 1;06491 -1;18410 -1;18686 -1;19478 -1;19677 -1;22768 -1;23026 -1;23293 -1;23385 -1;25791 -1;25929 -1;26669 -1;26924 -1;30534 -1;30601 -1;31034 -1;31113 -1;27738 -1;28392 -1;27900 -1;29061 -1;31422 -1;31488 -1;31786 -1;31864 -1;33179 -1;33257 -1;33850 -1;33905 -1;34080 -1;34171 -1;34262 -1;34367 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06491 R004.1546;18410 R004.1595;18686 R005.1614;19478 R004.1580;19677 R004.1550;22768 R004.1596;23026 R004.1553;23293 R004.1582;23385 R004.1554;25791 R004.1597;25929 R005.1615;26669 R004.1584;26924 R004.1558;30534 R004.1598;30601 R004.1561;31034 R004.1586;31113 R004.1562;27738 R004.1599;28392 R004.1565;27900 R004.1588;29061 R004.1566;31422 R005.1600;31488 R004.1569;31786 R004.1590;31864 R004.1570;33179 R005.1601;33257 R004.1573;33850 R004.1592;33905 R004.1574;34080 R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-290623) 67108864, degreeTerms% "06487 1;06490 -1;18524 -1;18750 -1;19563 -1;19772 -1;22768 -1;23026 -1;23293 -1;23385 -1;26182 -1;26348 -1;27025 -1;27145 -1;30534 -1;30601 -1;31034 -1;31113 -1;28491 -1;28612 -1;29152 -1;29296 -1;31422 -1;31488 -1;31786 -1;31864 -1;33391 -1;33469 -1;33950 -1;34001 -1;34080 -1;34171 -1;34262 -1;34367 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06490 R004.1546;18524 R005.1603;18750 R004.1551;19563 R004.1581;19772 R004.1552;22768 R004.1596;23026 R004.1553;23293 R004.1582;23385 R004.1554;26182 R005.1604;26348 R004.1559;27025 R005.1610;27145 R004.1560;30534 R004.1598;30601 R004.1561;31034 R004.1586;31113 R004.1562;28491 R005.1605;28612 R004.1567;29152 R004.1589;29296 R004.1568;31422 R005.1600;31488 R004.1569;31786 R004.1590;31864 R004.1570;33391 R005.1606;33469 R004.1575;33950 R004.1593;34001 R004.1576;34080 R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (246577) 67108864, degreeTerms% "06487 1;06489 -1;21880 -1;22296 -1;24249 -1;24378 -1;25791 -1;25929 -1;26669 -1;26924 -1;26182 -1;26348 -1;27025 -1;27145 -1;30534 -1;30601 -1;31034 -1;31113 -1;32226 -1;32292 -1;32726 -1;32804 -1;33179 -1;33257 -1;33850 -1;33905 -1;33391 -1;33469 -1;33950 -1;34001 -1;34080 -1;34171 -1;34262 -1;34367 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06489 R004.1546;21880 R005.1607;22296 R004.1555;24249 R004.1583;24378 R004.1556;25791 R004.1597;25929 R005.1615;26669 R004.1584;26924 R004.1558;26182 R005.1604;26348 R004.1559;27025 R005.1610;27145 R004.1560;30534 R004.1598;30601 R004.1561;31034 R004.1586;31113 R004.1562;32226 R005.1608;32292 R004.1571;32726 R004.1591;32804 R004.1572;33179 R005.1601;33257 R004.1573;33850 R004.1592;33905 R004.1574;33391 R005.1606;33469 R004.1575;33950 R004.1593;34001 R004.1576;34080 R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06487 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-367645) 16777216, degreeTerms% "06487 1;06488 -1;24731 -1;25213 -1;24960 -1;25412 -1;27738 -1;28392 -1;27900 -1;29061 -1;28491 -1;28612 -1;29152 -1;29296 -1;31422 -1;31488 -1;31786 -1;31864 -1;32226 -1;32292 -1;32726 -1;32804 -1;33179 -1;33257 -1;33850 -1;33905 -1;33391 -1;33469 -1;33950 -1;34001 -1;34080 -1;34171 -1;34262 -1;34367 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06488 R004.1546;24731 R005.1609;25213 R004.1563;24960 R004.1587;25412 R004.1564;27738 R004.1599;28392 R004.1565;27900 R004.1588;29061 R004.1566;28491 R005.1605;28612 R004.1567;29152 R004.1589;29296 R004.1568;31422 R005.1600;31488 R004.1569;31786 R004.1590;31864 R004.1570;32226 R005.1608;32292 R004.1571;32726 R004.1591;32804 R004.1572;33179 R005.1601;33257 R004.1573;33850 R004.1592;33905 R004.1574;33391 R005.1606;33469 R004.1575;33950 R004.1593;34001 R004.1576;34080 R005.1602;34171 R004.1577;34262 R004.1594;34367 R004.1578"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1572551) 33554432, degreeTerms% "02964 1;02967 -1;06500 -1;07999 -1;10245 -1;10841 -1;10515 -1;11406 -1;13700 -1;14220 -1;12688 -1;13257 -1;13691 -1;14187 -1;14836 -1;15031 -1;15222 -1;15384 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02967 P000.0048;06500 P000.0073;07999 P000.0051;10245 P000.0093;10841 P000.0052;12688 P000.0074;13257 P000.0055;13691 P000.0088;14187 P000.0056;10515 P000.0075;11406 P000.0059;13700 P000.0094;14220 P000.0060;14836 P000.0076;15031 P000.0082;15222 P000.0072;15384 P000.0064"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-17053) 2097152, degreeTerms% "02964 1;02976 -1;05763 -1;07999 -1;07965 -1;10841 -1;10168 -1;11406 -1;13298 -1;14220 -1;10101 -1;13257 -1;11323 -1;14187 -1;14628 -1;15031 -1;14983 -1;15384 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02976 P000.0048;05763 P000.0049;07965 P000.0050;07999 P000.0051;10841 P000.0052;10101 P000.0091;11323 P000.0054;13257 P000.0055;14187 P000.0056;10168 P000.0083;13298 P000.0058;11406 P000.0059;14220 P000.0060;14628 P000.0084;14983 P000.0062;15031 P000.0082;15384 P000.0064"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2195345) 33554432, degreeTerms% "02964 1;02971 -1;06491 -1;10245 -1;07965 -1;10841 -1;12699 -1;13700 -1;13298 -1;14220 -1;10498 -1;13691 -1;11323 -1;14187 -1;14747 -1;15222 -1;14983 -1;15384 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02971 P000.0048;06491 P000.0065;07965 P000.0050;10245 P000.0093;10841 P000.0052;10498 P000.0067;11323 P000.0054;13691 P000.0088;14187 P000.0056;12699 P000.0089;13298 P000.0058;13700 P000.0094;14220 P000.0060;14747 P000.0071;14983 P000.0062;15222 P000.0072;15384 P000.0064"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2552899) 67108864, degreeTerms% "02964 1;02965 -1;08877 -1;10515 -1;10168 -1;11406 -1;12699 -1;13700 -1;13298 -1;14220 -1;13514 -1;14836 -1;14628 -1;15031 -1;14747 -1;15222 -1;14983 -1;15384 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02965 P000.0048;08877 P000.0079;10168 P000.0083;12699 P000.0089;13298 P000.0058;10515 P000.0075;11406 P000.0059;13700 P000.0094;14220 P000.0060;13514 P000.0078;14628 P000.0084;14747 P000.0071;14983 P000.0062;14836 P000.0076;15031 P000.0082;15222 P000.0072;15384 P000.0064"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02964 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-716197) 67108864, degreeTerms% "02964 1;02966 -1;08701 -1;12688 -1;10101 -1;13257 -1;10498 -1;13691 -1;11323 -1;14187 -1;13514 -1;14836 -1;14628 -1;15031 -1;14747 -1;15222 -1;14983 -1;15384 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02966 P000.0048;08701 P000.0077;10101 P000.0091;10498 P000.0067;11323 P000.0054;12688 P000.0074;13257 P000.0055;13691 P000.0088;14187 P000.0056;13514 P000.0078;14628 P000.0084;14747 P000.0071;14983 P000.0062;14836 P000.0076;15031 P000.0082;15222 P000.0072;15384 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-769165) 33554432, degreeTerms% "06494 1;06500 -1;16592 -1;17365 -1;18687 -1;19678 -1;18752 -1;19775 -1;23027 -1;23386 -1;22293 -1;24377 -1;25928 -1;26923 -1;26349 -1;27147 -1;30602 -1;31114 -1;25214 -1;25413 -1;28393 -1;29062 -1;28614 -1;29298 -1;31489 -1;31865 -1;32293 -1;32805 -1;33258 -1;33906 -1;33471 -1;34003 -1;34172 -1;34368 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06500 R004.1546;16592 R004.1547;17365 R004.1548;18687 R005.1614;19678 R004.1550;18752 R004.1551;19775 R004.1552;23027 R004.1553;23386 R004.1554;22293 R004.1555;24377 R004.1556;25928 R005.1615;26923 R004.1558;26349 R004.1559;27147 R004.1560;30602 R004.1561;31114 R004.1562;25214 R004.1563;25413 R004.1564;28393 R004.1565;29062 R004.1566;28614 R004.1567;29298 R004.1568;31489 R004.1569;31865 R004.1570;32293 R004.1571;32805 R004.1572;33258 R004.1573;33906 R004.1574;33471 R004.1575;34003 R004.1576;34172 R004.1577;34368 R004.1578"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2331065) 67108864, degreeTerms% "06494 1;06499 -1;16995 -1;17365 -1;19479 -1;19678 -1;19566 -1;19775 -1;23294 -1;23386 -1;24247 -1;24377 -1;26668 -1;26923 -1;27027 -1;27147 -1;31035 -1;31114 -1;24966 -1;25413 -1;27907 -1;29062 -1;29154 -1;29298 -1;31787 -1;31865 -1;32727 -1;32805 -1;33851 -1;33906 -1;33952 -1;34003 -1;34263 -1;34368 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06499 R004.1546;16995 R004.1579;17365 R004.1548;19479 R004.1580;19678 R004.1550;19566 R004.1581;19775 R004.1552;23294 R004.1582;23386 R004.1554;24247 R004.1583;24377 R004.1556;26668 R004.1584;26923 R004.1558;27027 R005.1610;27147 R004.1560;31035 R004.1586;31114 R004.1562;24966 R004.1587;25413 R004.1564;27907 R004.1588;29062 R004.1566;29154 R004.1589;29298 R004.1568;31787 R004.1590;31865 R004.1570;32727 R004.1591;32805 R004.1572;33851 R004.1592;33906 R004.1574;33952 R004.1593;34003 R004.1576;34263 R004.1594;34368 R004.1578"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-359787) 16777216, degreeTerms% "06494 1;06498 -1;18410 -1;18687 -1;19479 -1;19678 -1;22769 -1;23027 -1;23294 -1;23386 -1;25790 -1;25928 -1;26668 -1;26923 -1;30535 -1;30602 -1;31035 -1;31114 -1;27738 -1;28393 -1;27907 -1;29062 -1;31423 -1;31489 -1;31787 -1;31865 -1;33180 -1;33258 -1;33851 -1;33906 -1;34081 -1;34172 -1;34263 -1;34368 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06498 R004.1546;18410 R005.1618;18687 R005.1614;19479 R004.1580;19678 R004.1550;22769 R004.1596;23027 R004.1553;23294 R004.1582;23386 R004.1554;25790 R004.1597;25928 R005.1615;26668 R004.1584;26923 R004.1558;30535 R004.1598;30602 R004.1561;31035 R004.1586;31114 R004.1562;27738 R005.1619;28393 R004.1565;27907 R004.1588;29062 R004.1566;31423 R005.1600;31489 R004.1569;31787 R004.1590;31865 R004.1570;33180 R005.1601;33258 R004.1573;33851 R004.1592;33906 R004.1574;34081 R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-297039) 33554432, degreeTerms% "06494 1;06497 -1;18528 -1;18752 -1;19566 -1;19775 -1;22769 -1;23027 -1;23294 -1;23386 -1;26185 -1;26349 -1;27027 -1;27147 -1;30535 -1;30602 -1;31035 -1;31114 -1;28493 -1;28614 -1;29154 -1;29298 -1;31423 -1;31489 -1;31787 -1;31865 -1;33393 -1;33471 -1;33952 -1;34003 -1;34081 -1;34172 -1;34263 -1;34368 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06497 R004.1546;18528 R005.1603;18752 R004.1551;19566 R004.1581;19775 R004.1552;22769 R004.1596;23027 R004.1553;23294 R004.1582;23386 R004.1554;26185 R005.1604;26349 R004.1559;27027 R005.1610;27147 R004.1560;30535 R004.1598;30602 R004.1561;31035 R004.1586;31114 R004.1562;28493 R005.1605;28614 R004.1567;29154 R004.1589;29298 R004.1568;31423 R005.1600;31489 R004.1569;31787 R004.1590;31865 R004.1570;33393 R005.1606;33471 R004.1575;33952 R004.1593;34003 R004.1576;34081 R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (216193) 67108864, degreeTerms% "06494 1;06496 -1;21877 -1;22293 -1;24247 -1;24377 -1;25790 -1;25928 -1;26668 -1;26923 -1;26185 -1;26349 -1;27027 -1;27147 -1;30535 -1;30602 -1;31035 -1;31114 -1;32227 -1;32293 -1;32727 -1;32805 -1;33180 -1;33258 -1;33851 -1;33906 -1;33393 -1;33471 -1;33952 -1;34003 -1;34081 -1;34172 -1;34263 -1;34368 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06496 R004.1546;21877 R005.1607;22293 R004.1555;24247 R004.1583;24377 R004.1556;25790 R004.1597;25928 R005.1615;26668 R004.1584;26923 R004.1558;26185 R005.1604;26349 R004.1559;27027 R005.1610;27147 R004.1560;30535 R004.1598;30602 R004.1561;31035 R004.1586;31114 R004.1562;32227 R005.1608;32293 R004.1571;32727 R004.1591;32805 R004.1572;33180 R005.1601;33258 R004.1573;33851 R004.1592;33906 R004.1574;33393 R005.1606;33471 R004.1575;33952 R004.1593;34003 R004.1576;34081 R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06494 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1919537) 33554432, degreeTerms% "06494 1;06495 -1;24737 -1;25214 -1;24966 -1;25413 -1;27738 -1;28393 -1;27907 -1;29062 -1;28493 -1;28614 -1;29154 -1;29298 -1;31423 -1;31489 -1;31787 -1;31865 -1;32227 -1;32293 -1;32727 -1;32805 -1;33180 -1;33258 -1;33851 -1;33906 -1;33393 -1;33471 -1;33952 -1;34003 -1;34081 -1;34172 -1;34263 -1;34368 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06495 R004.1546;24737 R005.1609;25214 R004.1563;24966 R004.1587;25413 R004.1564;27738 R005.1619;28393 R004.1565;27907 R004.1588;29062 R004.1566;28493 R005.1605;28614 R004.1567;29154 R004.1589;29298 R004.1568;31423 R005.1600;31489 R004.1569;31787 R004.1590;31865 R004.1570;32227 R005.1608;32293 R004.1571;32727 R004.1591;32805 R004.1572;33180 R005.1601;33258 R004.1573;33851 R004.1592;33906 R004.1574;33393 R005.1606;33471 R004.1575;33952 R004.1593;34003 R004.1576;34081 R005.1602;34172 R004.1577;34263 R004.1594;34368 R004.1578"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-60133) 16777216, degreeTerms% "03040 1;03043 -1;06507 -1;08039 -1;10231 -1;10888 -1;10522 -1;11446 -1;13707 -1;14273 -1;12709 -1;13328 -1;13679 -1;14258 -1;14850 -1;15100 -1;15247 -1;15409 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03043 P000.0048;06507 P000.0073;08039 P000.0051;10231 P000.0093;10888 P000.0052;12709 P000.0095;13328 P000.0055;13679 P000.0088;14258 P000.0056;10522 P000.0075;11446 P000.0059;13707 P000.0094;14273 P000.0060;14850 P000.0096;15100 P000.0082;15247 P000.0072;15409 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-78087) 67108864, degreeTerms% "03040 1;03052 -1;05806 -1;08039 -1;08032 -1;10888 -1;10195 -1;11446 -1;13336 -1;14273 -1;10188 -1;13328 -1;11437 -1;14258 -1;14640 -1;15100 -1;15078 -1;15409 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03052 P000.0048;05806 P000.0049;08032 P000.0050;08039 P000.0051;10888 P000.0052;10188 P000.0053;11437 P000.0054;13328 P000.0055;14258 P000.0056;10195 P000.0083;13336 P000.0058;11446 P000.0059;14273 P000.0060;14640 P000.0061;15078 P000.0062;15100 P000.0082;15409 P000.0064"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-59771) 8388608, degreeTerms% "03040 1;03047 -1;06470 -1;10231 -1;08032 -1;10888 -1;12603 -1;13707 -1;13336 -1;14273 -1;10491 -1;13679 -1;11437 -1;14258 -1;14788 -1;15247 -1;15078 -1;15409 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03047 P000.0048;06470 P000.0065;08032 P000.0050;10231 P000.0093;10888 P000.0052;10491 P000.0067;11437 P000.0054;13679 P000.0088;14258 P000.0056;12603 P000.0089;13336 P000.0058;13707 P000.0094;14273 P000.0060;14788 P000.0090;15078 P000.0062;15247 P000.0072;15409 P000.0064"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-271427) 33554432, degreeTerms% "03040 1;03041 -1;08751 -1;10522 -1;10195 -1;11446 -1;12603 -1;13707 -1;13336 -1;14273 -1;13562 -1;14850 -1;14640 -1;15100 -1;14788 -1;15247 -1;15078 -1;15409 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03041 P000.0048;08751 P000.0079;10195 P000.0083;12603 P000.0089;13336 P000.0058;10522 P000.0075;11446 P000.0059;13707 P000.0094;14273 P000.0060;13562 P000.0086;14640 P000.0061;14788 P000.0090;15078 P000.0062;14850 P000.0096;15100 P000.0082;15247 P000.0072;15409 P000.0064"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03040 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-677277) 67108864, degreeTerms% "03040 1;03042 -1;08897 -1;12709 -1;10188 -1;13328 -1;10491 -1;13679 -1;11437 -1;14258 -1;13562 -1;14850 -1;14640 -1;15100 -1;14788 -1;15247 -1;15078 -1;15409 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03042 P000.0048;08897 P000.0077;10188 P000.0053;10491 P000.0067;11437 P000.0054;12709 P000.0095;13328 P000.0055;13679 P000.0088;14258 P000.0056;13562 P000.0086;14640 P000.0061;14788 P000.0090;15078 P000.0062;14850 P000.0096;15100 P000.0082;15247 P000.0072;15409 P000.0064"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-326339) 67108864, degreeTerms% "06501 1;06507 -1;16593 -1;17366 -1;18684 -1;19680 -1;18753 -1;19776 -1;23028 -1;23388 -1;22297 -1;24379 -1;25927 -1;26926 -1;26352 -1;27150 -1;30603 -1;31115 -1;25216 -1;25415 -1;28396 -1;29065 -1;28617 -1;29301 -1;31490 -1;31866 -1;32294 -1;32806 -1;33259 -1;33907 -1;33472 -1;34004 -1;34173 -1;34369 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06507 R004.1546;16593 R004.1547;17366 R004.1548;18684 R005.1614;19680 R004.1550;18753 R004.1551;19776 R004.1552;23028 R004.1553;23388 R004.1554;22297 R004.1555;24379 R004.1556;25927 R005.1615;26926 R004.1558;26352 R004.1559;27150 R004.1560;30603 R004.1561;31115 R004.1562;25216 R004.1563;25415 R004.1564;28396 R004.1565;29065 R004.1566;28617 R004.1567;29301 R004.1568;31490 R004.1569;31866 R004.1570;32294 R004.1571;32806 R004.1572;33259 R004.1573;33907 R004.1574;33472 R004.1575;34004 R004.1576;34173 R004.1577;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1017367) 67108864, degreeTerms% "06501 1;06506 -1;17007 -1;17366 -1;19480 -1;19680 -1;19567 -1;19776 -1;23295 -1;23388 -1;24250 -1;24379 -1;26671 -1;26926 -1;27030 -1;27150 -1;31039 -1;31115 -1;24974 -1;25415 -1;27917 -1;29065 -1;29157 -1;29301 -1;31791 -1;31866 -1;32728 -1;32806 -1;33852 -1;33907 -1;33953 -1;34004 -1;34264 -1;34369 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06506 R004.1546;17007 R004.1579;17366 R004.1548;19480 R004.1580;19680 R004.1550;19567 R004.1581;19776 R004.1552;23295 R004.1582;23388 R004.1554;24250 R004.1583;24379 R004.1556;26671 R004.1584;26926 R004.1558;27030 R005.1610;27150 R004.1560;31039 R004.1586;31115 R004.1562;24974 R004.1587;25415 R004.1564;27917 R004.1588;29065 R004.1566;29157 R004.1589;29301 R004.1568;31791 R004.1590;31866 R004.1570;32728 R004.1591;32806 R004.1572;33852 R004.1592;33907 R004.1574;33953 R004.1593;34004 R004.1576;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4051) 67108864, degreeTerms% "06501 1;06505 -1;18408 -1;18684 -1;19480 -1;19680 -1;22770 -1;23028 -1;23295 -1;23388 -1;25789 -1;25927 -1;26671 -1;26926 -1;30539 -1;30603 -1;31039 -1;31115 -1;27746 -1;28396 -1;27917 -1;29065 -1;31427 -1;31490 -1;31791 -1;31866 -1;33181 -1;33259 -1;33852 -1;33907 -1;34082 -1;34173 -1;34264 -1;34369 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06505 R004.1546;18408 R005.1618;18684 R005.1614;19480 R004.1580;19680 R004.1550;22770 R004.1596;23028 R004.1553;23295 R004.1582;23388 R004.1554;25789 R004.1597;25927 R005.1615;26671 R004.1584;26926 R004.1558;30539 R004.1598;30603 R004.1561;31039 R004.1586;31115 R004.1562;27746 R005.1619;28396 R004.1565;27917 R004.1588;29065 R004.1566;31427 R005.1600;31490 R004.1569;31791 R004.1590;31866 R004.1570;33181 R005.1601;33259 R004.1573;33852 R004.1592;33907 R004.1574;34082 R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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

end EN.Certificate.ReplayDegreeRows.Rows07456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-578511) 67108864, degreeTerms% "06501 1;06504 -1;18525 -1;18753 -1;19567 -1;19776 -1;22770 -1;23028 -1;23295 -1;23388 -1;26184 -1;26352 -1;27030 -1;27150 -1;30539 -1;30603 -1;31039 -1;31115 -1;28496 -1;28617 -1;29157 -1;29301 -1;31427 -1;31490 -1;31791 -1;31866 -1;33394 -1;33472 -1;33953 -1;34004 -1;34082 -1;34173 -1;34264 -1;34369 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06504 R004.1546;18525 R005.1603;18753 R004.1551;19567 R004.1581;19776 R004.1552;22770 R004.1596;23028 R004.1553;23295 R004.1582;23388 R004.1554;26184 R005.1604;26352 R004.1559;27030 R005.1610;27150 R004.1560;30539 R004.1598;30603 R004.1561;31039 R004.1586;31115 R004.1562;28496 R005.1605;28617 R004.1567;29157 R004.1589;29301 R004.1568;31427 R005.1600;31490 R004.1569;31791 R004.1590;31866 R004.1570;33394 R005.1606;33472 R004.1575;33953 R004.1593;34004 R004.1576;34082 R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (432757) 33554432, degreeTerms% "06501 1;06503 -1;21881 -1;22297 -1;24250 -1;24379 -1;25789 -1;25927 -1;26671 -1;26926 -1;26184 -1;26352 -1;27030 -1;27150 -1;30539 -1;30603 -1;31039 -1;31115 -1;32228 -1;32294 -1;32728 -1;32806 -1;33181 -1;33259 -1;33852 -1;33907 -1;33394 -1;33472 -1;33953 -1;34004 -1;34082 -1;34173 -1;34264 -1;34369 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06503 R004.1546;21881 R005.1607;22297 R004.1555;24250 R004.1583;24379 R004.1556;25789 R004.1597;25927 R005.1615;26671 R004.1584;26926 R004.1558;26184 R005.1604;26352 R004.1559;27030 R005.1610;27150 R004.1560;30539 R004.1598;30603 R004.1561;31039 R004.1586;31115 R004.1562;32228 R005.1608;32294 R004.1571;32728 R004.1591;32806 R004.1572;33181 R005.1601;33259 R004.1573;33852 R004.1592;33907 R004.1574;33394 R005.1606;33472 R004.1575;33953 R004.1593;34004 R004.1576;34082 R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06501 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1261047) 67108864, degreeTerms% "06501 1;06502 -1;24749 -1;25216 -1;24974 -1;25415 -1;27746 -1;28396 -1;27917 -1;29065 -1;28496 -1;28617 -1;29157 -1;29301 -1;31427 -1;31490 -1;31791 -1;31866 -1;32228 -1;32294 -1;32728 -1;32806 -1;33181 -1;33259 -1;33852 -1;33907 -1;33394 -1;33472 -1;33953 -1;34004 -1;34082 -1;34173 -1;34264 -1;34369 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06502 R004.1546;24749 R005.1609;25216 R004.1563;24974 R004.1587;25415 R004.1564;27746 R005.1619;28396 R004.1565;27917 R004.1588;29065 R004.1566;28496 R005.1605;28617 R004.1567;29157 R004.1589;29301 R004.1568;31427 R005.1600;31490 R004.1569;31791 R004.1590;31866 R004.1570;32228 R005.1608;32294 R004.1571;32728 R004.1591;32806 R004.1572;33181 R005.1601;33259 R004.1573;33852 R004.1592;33907 R004.1574;33394 R005.1606;33472 R004.1575;33953 R004.1593;34004 R004.1576;34082 R005.1602;34173 R004.1577;34264 R004.1594;34369 R004.1578"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (515809) 67108864, degreeTerms% "03065 1;03069 -1;06514 -1;08046 -1;10253 -1;10922 -1;10585 -1;11459 -1;13775 -1;14286 -1;12592 -1;13367 -1;13806 -1;14318 -1;14786 -1;15107 -1;15254 -1;15416 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03069 P000.0048;06514 P000.0065;08046 P000.0050;10253 P000.0093;10922 P000.0052;10585 P000.0067;11459 P000.0054;13775 P000.0088;14286 P000.0056;12592 P000.0089;13367 P000.0058;13806 P000.0094;14318 P000.0060;14786 P000.0090;15107 P000.0062;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (183605) 67108864, degreeTerms% "03065 1;03074 -1;05814 -1;08046 -1;08064 -1;10922 -1;10209 -1;11459 -1;13348 -1;14286 -1;10181 -1;13367 -1;11471 -1;14318 -1;14636 -1;15107 -1;15123 -1;15416 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03074 P000.0048;05814 P000.0049;08046 P000.0050;08064 P000.0051;10922 P000.0052;10209 P000.0053;11459 P000.0054;13348 P000.0055;14286 P000.0056;10181 P000.0083;13367 P000.0058;11471 P000.0059;14318 P000.0060;14636 P000.0085;15107 P000.0062;15123 P000.0082;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1044761) 67108864, degreeTerms% "03065 1;03068 -1;06652 -1;10253 -1;08064 -1;10922 -1;12740 -1;13775 -1;13348 -1;14286 -1;10708 -1;13806 -1;11471 -1;14318 -1;14870 -1;15254 -1;15123 -1;15416 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03068 P000.0048;06652 P000.0073;08064 P000.0051;10253 P000.0093;10922 P000.0052;12740 P000.0074;13348 P000.0055;13775 P000.0088;14286 P000.0056;10708 P000.0075;11471 P000.0059;13806 P000.0094;14318 P000.0060;14870 P000.0096;15123 P000.0082;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-548271) 33554432, degreeTerms% "03065 1;03067 -1;08905 -1;10585 -1;10209 -1;11459 -1;12740 -1;13775 -1;13348 -1;14286 -1;13521 -1;14786 -1;14636 -1;15107 -1;14870 -1;15254 -1;15123 -1;15416 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03067 P000.0048;08905 P000.0077;10209 P000.0053;10585 P000.0067;11459 P000.0054;12740 P000.0074;13348 P000.0055;13775 P000.0088;14286 P000.0056;13521 P000.0086;14636 P000.0085;14786 P000.0090;15107 P000.0062;14870 P000.0096;15123 P000.0082;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03065 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1719323) 67108864, degreeTerms% "03065 1;03066 -1;08715 -1;12592 -1;10181 -1;13367 -1;10708 -1;13806 -1;11471 -1;14318 -1;13521 -1;14786 -1;14636 -1;15107 -1;14870 -1;15254 -1;15123 -1;15416 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03066 P000.0048;08715 P000.0079;10181 P000.0083;12592 P000.0089;13367 P000.0058;10708 P000.0075;11471 P000.0059;13806 P000.0094;14318 P000.0060;13521 P000.0086;14636 P000.0085;14786 P000.0090;15107 P000.0062;14870 P000.0096;15123 P000.0082;15254 P000.0072;15416 P000.0064"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-285405) 33554432, degreeTerms% "06508 1;06514 -1;16594 -1;17367 -1;18688 -1;19690 -1;18763 -1;19778 -1;23040 -1;23390 -1;22271 -1;24381 -1;25931 -1;26938 -1;26337 -1;27151 -1;30604 -1;31116 -1;25217 -1;25422 -1;28405 -1;29073 -1;28626 -1;29311 -1;31491 -1;31867 -1;32295 -1;32807 -1;33260 -1;33908 -1;33473 -1;34005 -1;34174 -1;34370 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06514 R004.1546;16594 R004.1547;17367 R004.1548;18688 R005.1614;19690 R004.1550;18763 R004.1551;19778 R004.1552;23040 R004.1553;23390 R004.1554;22271 R004.1555;24381 R004.1556;25931 R005.1615;26938 R004.1558;26337 R004.1559;27151 R004.1560;30604 R004.1561;31116 R004.1562;25217 R004.1563;25422 R004.1564;28405 R004.1565;29073 R004.1566;28626 R004.1567;29311 R004.1568;31491 R005.1616;31867 R005.1617;32295 R004.1571;32807 R004.1572;33260 R004.1573;33908 R004.1574;33473 R004.1575;34005 R004.1576;34174 R004.1577;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-154643) 16777216, degreeTerms% "06508 1;06513 -1;17008 -1;17367 -1;19481 -1;19690 -1;19569 -1;19778 -1;23297 -1;23390 -1;24243 -1;24381 -1;26673 -1;26938 -1;27021 -1;27151 -1;31040 -1;31116 -1;24980 -1;25422 -1;27924 -1;29073 -1;29167 -1;29311 -1;31802 -1;31867 -1;32729 -1;32807 -1;33853 -1;33908 -1;33954 -1;34005 -1;34265 -1;34370 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06513 R004.1546;17008 R004.1579;17367 R004.1548;19481 R004.1580;19690 R004.1550;19569 R004.1581;19778 R004.1552;23297 R004.1582;23390 R004.1554;24243 R005.1611;24381 R004.1556;26673 R004.1584;26938 R004.1558;27021 R004.1585;27151 R004.1560;31040 R004.1586;31116 R004.1562;24980 R004.1587;25422 R004.1564;27924 R004.1588;29073 R004.1566;29167 R004.1589;29311 R004.1568;31802 R004.1590;31867 R005.1617;32729 R004.1591;32807 R004.1572;33853 R004.1592;33908 R004.1574;33954 R004.1593;34005 R004.1576;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-513227) 33554432, degreeTerms% "06508 1;06512 -1;18419 -1;18688 -1;19481 -1;19690 -1;22773 -1;23040 -1;23297 -1;23390 -1;25802 -1;25931 -1;26673 -1;26938 -1;30540 -1;30604 -1;31040 -1;31116 -1;27753 -1;28405 -1;27924 -1;29073 -1;31437 -1;31491 -1;31802 -1;31867 -1;33182 -1;33260 -1;33853 -1;33908 -1;34083 -1;34174 -1;34265 -1;34370 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06512 R004.1546;18419 R004.1595;18688 R005.1614;19481 R004.1580;19690 R004.1550;22773 R004.1596;23040 R004.1553;23297 R004.1582;23390 R004.1554;25802 R004.1597;25931 R005.1615;26673 R004.1584;26938 R004.1558;30540 R004.1598;30604 R004.1561;31040 R004.1586;31116 R004.1562;27753 R004.1599;28405 R004.1565;27924 R004.1588;29073 R004.1566;31437 R005.1600;31491 R005.1616;31802 R004.1590;31867 R005.1617;33182 R005.1601;33260 R004.1573;33853 R004.1592;33908 R004.1574;34083 R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1527765) 67108864, degreeTerms% "06508 1;06511 -1;18529 -1;18763 -1;19569 -1;19778 -1;22773 -1;23040 -1;23297 -1;23390 -1;26171 -1;26337 -1;27021 -1;27151 -1;30540 -1;30604 -1;31040 -1;31116 -1;28505 -1;28626 -1;29167 -1;29311 -1;31437 -1;31491 -1;31802 -1;31867 -1;33395 -1;33473 -1;33954 -1;34005 -1;34083 -1;34174 -1;34265 -1;34370 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06511 R004.1546;18529 R005.1603;18763 R004.1551;19569 R004.1581;19778 R004.1552;22773 R004.1596;23040 R004.1553;23297 R004.1582;23390 R004.1554;26171 R005.1604;26337 R004.1559;27021 R004.1585;27151 R004.1560;30540 R004.1598;30604 R004.1561;31040 R004.1586;31116 R004.1562;28505 R005.1605;28626 R004.1567;29167 R004.1589;29311 R004.1568;31437 R005.1600;31491 R005.1616;31802 R004.1590;31867 R005.1617;33395 R005.1606;33473 R004.1575;33954 R004.1593;34005 R004.1576;34083 R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1298255) 67108864, degreeTerms% "06508 1;06510 -1;21858 -1;22271 -1;24243 -1;24381 -1;25802 -1;25931 -1;26673 -1;26938 -1;26171 -1;26337 -1;27021 -1;27151 -1;30540 -1;30604 -1;31040 -1;31116 -1;32229 -1;32295 -1;32729 -1;32807 -1;33182 -1;33260 -1;33853 -1;33908 -1;33395 -1;33473 -1;33954 -1;34005 -1;34083 -1;34174 -1;34265 -1;34370 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06510 R004.1546;21858 R005.1607;22271 R004.1555;24243 R005.1611;24381 R004.1556;25802 R004.1597;25931 R005.1615;26673 R004.1584;26938 R004.1558;26171 R005.1604;26337 R004.1559;27021 R004.1585;27151 R004.1560;30540 R004.1598;30604 R004.1561;31040 R004.1586;31116 R004.1562;32229 R005.1608;32295 R004.1571;32729 R004.1591;32807 R004.1572;33182 R005.1601;33260 R004.1573;33853 R004.1592;33908 R004.1574;33395 R005.1606;33473 R004.1575;33954 R004.1593;34005 R004.1576;34083 R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06508 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-558545) 33554432, degreeTerms% "06508 1;06509 -1;24750 -1;25217 -1;24980 -1;25422 -1;27753 -1;28405 -1;27924 -1;29073 -1;28505 -1;28626 -1;29167 -1;29311 -1;31437 -1;31491 -1;31802 -1;31867 -1;32229 -1;32295 -1;32729 -1;32807 -1;33182 -1;33260 -1;33853 -1;33908 -1;33395 -1;33473 -1;33954 -1;34005 -1;34083 -1;34174 -1;34265 -1;34370 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06509 R004.1546;24750 R005.1609;25217 R004.1563;24980 R004.1587;25422 R004.1564;27753 R004.1599;28405 R004.1565;27924 R004.1588;29073 R004.1566;28505 R005.1605;28626 R004.1567;29167 R004.1589;29311 R004.1568;31437 R005.1600;31491 R005.1616;31802 R004.1590;31867 R005.1617;32229 R005.1608;32295 R004.1571;32729 R004.1591;32807 R004.1572;33182 R005.1601;33260 R004.1573;33853 R004.1592;33908 R004.1574;33395 R005.1606;33473 R004.1575;33954 R004.1593;34005 R004.1576;34083 R005.1602;34174 R004.1577;34265 R004.1594;34370 R004.1578"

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
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1507543) 67108864, degreeTerms% "06515 1;06521 -1;16595 -1;17369 -1;18690 -1;19691 -1;18764 -1;19779 -1;23041 -1;23391 -1;22275 -1;24383 -1;25933 -1;26939 -1;26339 -1;27152 -1;30605 -1;31117 -1;25204 -1;25417 -1;28398 -1;29067 -1;28619 -1;29303 -1;31492 -1;31868 -1;32296 -1;32808 -1;33261 -1;33909 -1;33474 -1;34006 -1;34175 -1;34371 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06521 R004.1546;16595 R004.1547;17369 R004.1548;18690 R005.1614;19691 R004.1550;18764 R004.1551;19779 R004.1552;23041 R004.1553;23391 R004.1554;22275 R004.1555;24383 R004.1556;25933 R005.1615;26939 R004.1558;26339 R004.1559;27152 R004.1560;30605 R004.1561;31117 R004.1562;25204 R004.1563;25417 R004.1564;28398 R004.1565;29067 R004.1566;28619 R004.1567;29303 R004.1568;31492 R004.1569;31868 R004.1570;32296 R004.1571;32808 R004.1572;33261 R004.1573;33909 R004.1574;33474 R004.1575;34006 R004.1576;34175 R004.1577;34371 R004.1578"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06515 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1217887) 67108864, degreeTerms% "06515 1;06520 -1;17009 -1;17369 -1;19482 -1;19691 -1;19570 -1;19779 -1;23298 -1;23391 -1;24245 -1;24383 -1;26674 -1;26939 -1;27023 -1;27152 -1;31041 -1;31117 -1;24977 -1;25417 -1;27920 -1;29067 -1;29159 -1;29303 -1;31793 -1;31868 -1;32730 -1;32808 -1;33854 -1;33909 -1;33955 -1;34006 -1;34266 -1;34371 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06520 R004.1546;17009 R004.1579;17369 R004.1548;19482 R004.1580;19691 R004.1550;19570 R004.1581;19779 R004.1552;23298 R004.1582;23391 R004.1554;24245 R005.1611;24383 R004.1556;26674 R004.1584;26939 R004.1558;27023 R004.1585;27152 R004.1560;31041 R004.1586;31117 R004.1562;24977 R004.1587;25417 R004.1564;27920 R004.1588;29067 R004.1566;29159 R004.1589;29303 R004.1568;31793 R004.1590;31868 R004.1570;32730 R004.1591;32808 R004.1572;33854 R004.1592;33909 R004.1574;33955 R004.1593;34006 R004.1576;34266 R004.1594;34371 R004.1578"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07472
end
