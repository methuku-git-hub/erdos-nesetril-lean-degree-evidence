module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-214837) 16777216, degreeTerms% "00932 1;00934 -1;04014 -1;04171 -1;04582 -1;04662 -1;05604 -2;05776 -2;06707 -2;06907 -2;07777 -1;07977 -1;08104 -1;08194 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00934 P001.0523;04014 P001.0562;04171 P001.0540;04582 P001.0555;04662 P001.0541;05604 P001.0563;05776 P001.0544;06707 P001.0557;06907 P001.0545;05604 P001.0564;05776 P001.0548;06707 P001.0559;06907 P001.0549;07777 P001.0565;07977 P001.0552;08104 P001.0561;08194 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (16357) 67108864, degreeTerms% "00932 1;00933 -1;04813 -1;04878 -1;05530 -1;05731 -1;05604 -1;05776 -1;06707 -1;06907 -1;07243 -1;07353 -1;07746 -1;07946 -1;07777 -1;07977 -1;08104 -1;08194 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00933 P001.0566;04813 P001.0567;04878 P001.0542;05530 P001.0556;05731 P001.0543;05604 P001.0563;05776 P001.0544;06707 P001.0557;06907 P001.0545;07243 P001.0568;07353 P001.0550;07746 P001.0560;07946 P001.0551;07777 P001.0565;07977 P001.0552;08104 P001.0561;08194 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (16357) 67108864, degreeTerms% "00932 1;00933 -1;04813 -1;04878 -1;05530 -1;05731 -1;05604 -1;05776 -1;06707 -1;06907 -1;07243 -1;07353 -1;07746 -1;07946 -1;07777 -1;07977 -1;08104 -1;08194 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1105609) 67108864, degreeTerms% "03986 1;03991 -1;15978 -1;16049 -1;16308 -1;16488 -1;16352 -1;16585 -1;17702 -1;17828 -1;16748 -2;16975 -2;18160 -2;18563 -2;18258 -2;18685 -2;19160 -2;19679 -2;19405 -1;19468 -1;20077 -1;20397 -1;20180 -1;20448 -1;20537 -1;20643 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03991 P002.0652;15978 P005.1612;16049 P005.1613;16308 P005.1614;16488 P005.1615;16352 P005.1616;16585 P005.1617;17702 P005.1618;17828 P005.1619;16748 P005.1620;16975 P005.1621;18160 P005.1622;18563 P005.1623;18258 P005.1624;18685 P005.1625;19160 P005.1626;19679 P005.1627;16748 P005.1628;16975 P005.1629;18160 P005.1630;18563 P005.1631;18258 P005.1632;18685 P005.1633;19160 P005.1634;19679 P005.1635;19405 P005.1636;19468 P005.1637;20077 P005.1638;20397 P005.1639;20180 P005.1640;20448 P005.1641;20537 P005.1642;20643 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-708539) 33554432, degreeTerms% "03986 1;03990 -1;16023 -1;16049 -1;16440 -1;16488 -1;16531 -1;16585 -1;17790 -1;17828 -1;16914 -2;16975 -2;18472 -2;18563 -2;18639 -2;18685 -2;19613 -2;19679 -2;18988 -1;19468 -1;20368 -1;20397 -1;20421 -1;20448 -1;20585 -1;20643 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03990 P002.0652;16023 P005.1676;16049 P005.1613;16440 P005.1645;16488 P005.1615;16531 P005.1646;16585 P005.1617;17790 P005.1647;17828 P005.1619;16914 P005.1677;16975 P005.1621;18472 P005.1649;18563 P005.1623;18639 P005.1650;18685 P005.1625;19613 P005.1651;19679 P005.1627;16914 P005.1678;16975 P005.1629;18472 P005.1653;18563 P005.1631;18639 P005.1654;18685 P005.1633;19613 P005.1655;19679 P005.1635;18988 P005.1656;19468 P005.1637;20368 P005.1657;20397 P005.1639;20421 P005.1658;20448 P005.1641;20585 P005.1659;20643 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1216363) 67108864, degreeTerms% "03986 1;03989 -1;16233 -1;16308 -1;16440 -1;16488 -1;17682 -1;17702 -1;17790 -1;17828 -1;18087 -2;18160 -2;18472 -2;18563 -2;19105 -2;19160 -2;19613 -2;19679 -2;20038 -1;20077 -1;20368 -1;20397 -1;20489 -1;20537 -1;20585 -1;20643 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03989 P002.0652;16233 P005.1660;16308 P005.1614;16440 P005.1645;16488 P005.1615;17682 P005.1661;17702 P005.1618;17790 P005.1647;17828 P005.1619;18087 P005.1662;18160 P005.1622;18472 P005.1649;18563 P005.1623;19105 P005.1663;19160 P005.1626;19613 P005.1651;19679 P005.1627;18087 P005.1664;18160 P005.1630;18472 P005.1653;18563 P005.1631;19105 P005.1665;19160 P005.1634;19613 P005.1655;19679 P005.1635;20038 P005.1666;20077 P005.1638;20368 P005.1657;20397 P005.1639;20489 P005.1667;20537 P005.1642;20585 P005.1659;20643 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (109867) 16777216, degreeTerms% "03986 1;03988 -1;16287 -1;16352 -1;16531 -1;16585 -1;17682 -1;17702 -1;17790 -1;17828 -1;18221 -2;18258 -2;18639 -2;18685 -2;19105 -2;19160 -2;19613 -2;19679 -2;20141 -1;20180 -1;20421 -1;20448 -1;20489 -1;20537 -1;20585 -1;20643 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03988 P002.0652;16287 P005.1668;16352 P005.1616;16531 P005.1646;16585 P005.1617;17682 P005.1661;17702 P005.1618;17790 P005.1647;17828 P005.1619;18221 P005.1669;18258 P005.1624;18639 P005.1650;18685 P005.1625;19105 P005.1663;19160 P005.1626;19613 P005.1651;19679 P005.1627;18221 P005.1670;18258 P005.1632;18639 P005.1654;18685 P005.1633;19105 P005.1665;19160 P005.1634;19613 P005.1655;19679 P005.1635;20141 P005.1671;20180 P005.1640;20421 P005.1658;20448 P005.1641;20489 P005.1667;20537 P005.1642;20585 P005.1659;20643 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (950723) 67108864, degreeTerms% "03986 1;03987 -1;16698 -1;16748 -1;16914 -1;16975 -1;18087 -1;18160 -1;18472 -1;18563 -1;18221 -1;18258 -1;18639 -1;18685 -1;19105 -1;19160 -1;19613 -1;19679 -1;18939 -1;19405 -1;18988 -1;19468 -1;20038 -1;20077 -1;20368 -1;20397 -1;20141 -1;20180 -1;20421 -1;20448 -1;20489 -1;20537 -1;20585 -1;20643 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03987 P005.1672;16698 P005.1673;16748 P005.1620;16914 P005.1677;16975 P005.1621;18087 P005.1662;18160 P005.1622;18472 P005.1649;18563 P005.1623;18221 P005.1669;18258 P005.1624;18639 P005.1650;18685 P005.1625;19105 P005.1663;19160 P005.1626;19613 P005.1651;19679 P005.1627;18939 P005.1674;19405 P005.1636;18988 P005.1656;19468 P005.1637;20038 P005.1666;20077 P005.1638;20368 P005.1657;20397 P005.1639;20141 P005.1671;20180 P005.1640;20421 P005.1658;20448 P005.1641;20489 P005.1667;20537 P005.1642;20585 P005.1659;20643 P005.1643"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (950723) 67108864, degreeTerms% "03986 1;03987 -1;16698 -1;16748 -1;16914 -1;16975 -1;18087 -1;18160 -1;18472 -1;18563 -1;18221 -1;18258 -1;18639 -1;18685 -1;19105 -1;19160 -1;19613 -1;19679 -1;18939 -1;19405 -1;18988 -1;19468 -1;20038 -1;20077 -1;20368 -1;20397 -1;20141 -1;20180 -1;20421 -1;20448 -1;20489 -1;20537 -1;20585 -1;20643 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-271223) 67108864, degreeTerms% "00344 1;00347 -1;01155 -1;01493 -1;02079 -1;02318 -1;02579 -1;02833 -1;03135 -1;03381 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00347 P001.0481;01155 P001.0572;01493 P001.0524;02079 P001.0532;02318 P001.0526;02579 P001.0573;02833 P001.0528;03135 P001.0534;03381 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1778599) 67108864, degreeTerms% "00344 1;00357 -1;00918 -1;01493 -1;01566 -1;02318 -1;02443 -1;02833 -1;02947 -1;03381 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00357 P001.0481;00918 P001.0523;01493 P001.0524;01566 P001.0525;02318 P001.0526;02443 P001.0577;02833 P001.0528;02947 P001.0570;03381 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-745651) 33554432, degreeTerms% "00344 1;00346 -1;01192 -1;02079 -1;01566 -1;02318 -1;02643 -1;03135 -1;02947 -1;03381 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00346 P001.0481;01192 P001.0535;01566 P001.0525;02079 P001.0532;02318 P001.0526;02643 P001.0536;02947 P001.0570;03135 P001.0534;03381 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1444723) 67108864, degreeTerms% "00344 1;00345 -1;01873 -1;02579 -1;02443 -1;02833 -1;02643 -1;03135 -1;02947 -1;03381 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00345 P001.0481;01873 P001.0537;02443 P001.0577;02579 P001.0573;02833 P001.0528;02643 P001.0536;02947 P001.0570;03135 P001.0534;03381 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (256135) 16777216, degreeTerms% "01151 1;01155 -1;03997 -1;04270 -1;05254 -1;05899 -1;05524 -1;06444 -1;08377 -1;08955 -1;06085 -1;06429 -1;08675 -1;08933 -1;09644 -1;10231 -1;10654 -1;10888 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01155 P002.0680;03997 P002.0681;04270 P002.0653;05254 P002.0669;05899 P002.0655;06085 P002.0677;06429 P002.0657;08675 P002.0671;08933 P002.0659;05524 P002.0682;06444 P002.0661;08377 P002.0673;08955 P002.0663;09644 P002.0679;10231 P002.0665;10654 P002.0675;10888 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-224259) 67108864, degreeTerms% "01151 1;01160 -1;03984 -1;04270 -1;05239 -1;05899 -1;06093 -1;06444 -1;08697 -1;08955 -1;05516 -1;06429 -1;08362 -1;08933 -1;09629 -1;10231 -1;10639 -1;10888 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01160 P002.0680;03984 P002.0652;04270 P002.0653;05239 P002.0654;05899 P002.0655;05516 P002.0656;06429 P002.0657;08362 P002.0658;08933 P002.0659;06093 P002.0660;06444 P002.0661;08697 P002.0662;08955 P002.0663;09629 P002.0664;10231 P002.0665;10639 P002.0666;10888 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (708645) 67108864, degreeTerms% "01151 1;01154 -1;04919 -1;05254 -1;05239 -1;05899 -1;08259 -1;08377 -1;08697 -1;08955 -1;08244 -1;08675 -1;08362 -1;08933 -1;10370 -1;10654 -1;10639 -1;10888 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01154 P002.0680;04919 P002.0668;05239 P002.0654;05254 P002.0669;05899 P002.0655;08244 P002.0670;08362 P002.0658;08675 P002.0671;08933 P002.0659;08259 P002.0672;08697 P002.0662;08377 P002.0673;08955 P002.0663;10370 P002.0674;10639 P002.0666;10654 P002.0675;10888 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (720057) 67108864, degreeTerms% "01151 1;01152 -1;05093 -1;05524 -1;06093 -1;06444 -1;08259 -1;08377 -1;08697 -1;08955 -1;09518 -1;09644 -1;09629 -1;10231 -1;10370 -1;10654 -1;10639 -1;10888 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01152 P002.0680;05093 P002.0683;06093 P002.0660;05524 P002.0682;06444 P002.0661;08259 P002.0672;08697 P002.0662;08377 P002.0673;08955 P002.0663;09518 P002.0678;09629 P002.0664;09644 P002.0679;10231 P002.0665;10370 P002.0674;10639 P002.0666;10654 P002.0675;10888 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1165533) 67108864, degreeTerms% "01151 1;01153 -1;05084 -1;06085 -1;05516 -1;06429 -1;08244 -1;08675 -1;08362 -1;08933 -1;09518 -1;09644 -1;09629 -1;10231 -1;10370 -1;10654 -1;10639 -1;10888 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01153 P002.0680;05084 P002.0676;05516 P002.0656;06085 P002.0677;06429 P002.0657;08244 P002.0670;08362 P002.0658;08675 P002.0671;08933 P002.0659;09518 P002.0678;09629 P002.0664;09644 P002.0679;10231 P002.0665;10370 P002.0674;10639 P002.0666;10654 P002.0675;10888 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-31411) 16777216, degreeTerms% "03992 1;03997 -1;15979 -1;16050 -1;16309 -1;16489 -1;16351 -1;16584 -1;17703 -1;17829 -1;16749 -2;16976 -2;18161 -2;18564 -2;18257 -2;18684 -2;19161 -2;19680 -2;19406 -1;19469 -1;20078 -1;20398 -1;20179 -1;20447 -1;20538 -1;20644 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03997 P002.0652;15979 P005.1612;16050 P005.1613;16309 P005.1614;16489 P005.1615;16351 P005.1616;16584 P005.1617;17703 P005.1618;17829 P005.1619;16749 P005.1620;16976 P005.1621;18161 P005.1622;18564 P005.1623;18257 P005.1624;18684 P005.1625;19161 P005.1626;19680 P005.1627;16749 P005.1628;16976 P005.1629;18161 P005.1630;18564 P005.1631;18257 P005.1632;18684 P005.1633;19161 P005.1634;19680 P005.1635;19406 P005.1636;19469 P005.1637;20078 P005.1638;20398 P005.1639;20179 P005.1640;20447 P005.1641;20538 P005.1642;20644 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-972097) 67108864, degreeTerms% "03992 1;03996 -1;16024 -1;16050 -1;16442 -1;16489 -1;16530 -1;16584 -1;17791 -1;17829 -1;16915 -2;16976 -2;18473 -2;18564 -2;18638 -2;18684 -2;19614 -2;19680 -2;18989 -1;19469 -1;20369 -1;20398 -1;20420 -1;20447 -1;20586 -1;20644 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03996 P002.0652;16024 P005.1676;16050 P005.1613;16442 P005.1645;16489 P005.1615;16530 P005.1646;16584 P005.1617;17791 P005.1647;17829 P005.1619;16915 P005.1677;16976 P005.1621;18473 P005.1649;18564 P005.1623;18638 P005.1650;18684 P005.1625;19614 P005.1651;19680 P005.1627;16915 P005.1678;16976 P005.1629;18473 P005.1653;18564 P005.1631;18638 P005.1654;18684 P005.1633;19614 P005.1655;19680 P005.1635;18989 P005.1656;19469 P005.1637;20369 P005.1657;20398 P005.1639;20420 P005.1658;20447 P005.1641;20586 P005.1659;20644 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1430451) 67108864, degreeTerms% "03992 1;03995 -1;16234 -1;16309 -1;16442 -1;16489 -1;17683 -1;17703 -1;17791 -1;17829 -1;18088 -2;18161 -2;18473 -2;18564 -2;19106 -2;19161 -2;19614 -2;19680 -2;20039 -1;20078 -1;20369 -1;20398 -1;20490 -1;20538 -1;20586 -1;20644 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03995 P002.0652;16234 P005.1660;16309 P005.1614;16442 P005.1645;16489 P005.1615;17683 P005.1661;17703 P005.1618;17791 P005.1647;17829 P005.1619;18088 P005.1662;18161 P005.1622;18473 P005.1649;18564 P005.1623;19106 P005.1663;19161 P005.1626;19614 P005.1651;19680 P005.1627;18088 P005.1664;18161 P005.1630;18473 P005.1653;18564 P005.1631;19106 P005.1665;19161 P005.1634;19614 P005.1655;19680 P005.1635;20039 P005.1666;20078 P005.1638;20369 P005.1657;20398 P005.1639;20490 P005.1667;20538 P005.1642;20586 P005.1659;20644 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1105563) 67108864, degreeTerms% "03992 1;03994 -1;16285 -1;16351 -1;16530 -1;16584 -1;17683 -1;17703 -1;17791 -1;17829 -1;18220 -2;18257 -2;18638 -2;18684 -2;19106 -2;19161 -2;19614 -2;19680 -2;20140 -1;20179 -1;20420 -1;20447 -1;20490 -1;20538 -1;20586 -1;20644 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03994 P002.0652;16285 P005.1668;16351 P005.1616;16530 P005.1646;16584 P005.1617;17683 P005.1661;17703 P005.1618;17791 P005.1647;17829 P005.1619;18220 P005.1669;18257 P005.1624;18638 P005.1650;18684 P005.1625;19106 P005.1663;19161 P005.1626;19614 P005.1651;19680 P005.1627;18220 P005.1670;18257 P005.1632;18638 P005.1654;18684 P005.1633;19106 P005.1665;19161 P005.1634;19614 P005.1655;19680 P005.1635;20140 P005.1671;20179 P005.1640;20420 P005.1658;20447 P005.1641;20490 P005.1667;20538 P005.1642;20586 P005.1659;20644 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1373951) 67108864, degreeTerms% "03992 1;03993 -1;16699 -1;16749 -1;16915 -1;16976 -1;18088 -1;18161 -1;18473 -1;18564 -1;18220 -1;18257 -1;18638 -1;18684 -1;19106 -1;19161 -1;19614 -1;19680 -1;18940 -1;19406 -1;18989 -1;19469 -1;20039 -1;20078 -1;20369 -1;20398 -1;20140 -1;20179 -1;20420 -1;20447 -1;20490 -1;20538 -1;20586 -1;20644 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03993 P005.1672;16699 P005.1673;16749 P005.1620;16915 P005.1677;16976 P005.1621;18088 P005.1662;18161 P005.1622;18473 P005.1649;18564 P005.1623;18220 P005.1669;18257 P005.1624;18638 P005.1650;18684 P005.1625;19106 P005.1663;19161 P005.1626;19614 P005.1651;19680 P005.1627;18940 P005.1674;19406 P005.1636;18989 P005.1656;19469 P005.1637;20039 P005.1666;20078 P005.1638;20369 P005.1657;20398 P005.1639;20140 P005.1671;20179 P005.1640;20420 P005.1658;20447 P005.1641;20490 P005.1667;20538 P005.1642;20586 P005.1659;20644 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1373951) 67108864, degreeTerms% "03992 1;03993 -1;16699 -1;16749 -1;16915 -1;16976 -1;18088 -1;18161 -1;18473 -1;18564 -1;18220 -1;18257 -1;18638 -1;18684 -1;19106 -1;19161 -1;19614 -1;19680 -1;18940 -1;19406 -1;18989 -1;19469 -1;20039 -1;20078 -1;20369 -1;20398 -1;20140 -1;20179 -1;20420 -1;20447 -1;20490 -1;20538 -1;20586 -1;20644 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00079 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1020899) 67108864, degreeTerms% "00079 1;00082 -1;00301 -1;00608 -1;00535 -1;00688 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00082 P001.0443;00301 P001.0477;00535 P001.0604;00608 P001.0479;00688 P001.0602"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00079 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-250531) 8388608, degreeTerms% "00079 1;00080 -1;00464 -1;00608 -1;00590 -1;00688 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00080 P001.0443;00464 P001.0483;00590 P001.0482;00608 P001.0479;00688 P001.0602"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00079 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-19343) 33554432, degreeTerms% "00079 1;00088 -1;00287 -1;00535 -1;00590 -1;00688 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00088 P001.0443;00287 P001.0481;00535 P001.0604;00590 P001.0482;00688 P001.0602"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-28879) 16777216, degreeTerms% "00453 1;00455 -1;01182 -1;01671 -1;02211 -1;02397 -1;02737 -1;03069 -1;03267 -1;03513 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00455 P001.0481;01182 P001.0580;01671 P001.0525;02211 P001.0532;02397 P001.0526;02737 P001.0581;03069 P001.0570;03267 P001.0534;03513 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1568617) 33554432, degreeTerms% "00453 1;00464 -1;00991 -1;01671 -1;01666 -1;02397 -1;02495 -1;03069 -1;03057 -1;03513 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00464 P001.0481;00991 P001.0523;01666 P001.0524;01671 P001.0525;02397 P001.0526;02495 P001.0527;03057 P001.0528;03069 P001.0570;03513 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (403455) 67108864, degreeTerms% "00453 1;00458 -1;01171 -1;02211 -1;01666 -1;02397 -1;02719 -1;03267 -1;03057 -1;03513 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00458 P001.0481;01171 P001.0531;01666 P001.0524;02211 P001.0532;02397 P001.0526;02719 P001.0533;03057 P001.0528;03267 P001.0534;03513 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-384827) 33554432, degreeTerms% "00453 1;00454 -1;02017 -1;02737 -1;02495 -1;03069 -1;02719 -1;03267 -1;03057 -1;03513 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00454 P001.0481;02017 P001.0537;02495 P001.0527;02719 P001.0533;03057 P001.0528;02737 P001.0581;03069 P001.0570;03267 P001.0534;03513 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-438887) 67108864, degreeTerms% "00292 1;00301 -1;00889 -1;01539 -1;01459 -1;02289 -1;02432 -1;02942 -1;02801 -1;03352 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00301 P001.0481;00889 P001.0523;01459 P002.0684;01539 P001.0525;02289 P002.0685;02432 P001.0527;02801 P001.0528;02942 P001.0529;03352 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows02256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-34871) 8388608, degreeTerms% "00292 1;00294 -1;01181 -1;01539 -1;02046 -1;02289 -1;02736 -1;02942 -1;03106 -1;03352 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00294 P001.0481;01181 P001.0535;01539 P001.0525;02046 P001.0532;02289 P002.0685;02736 P001.0536;02942 P001.0529;03106 P001.0534;03352 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-234943) 16777216, degreeTerms% "00292 1;00297 -1;01117 -1;01459 -1;02046 -1;02289 -1;02560 -1;02801 -1;03106 -1;03352 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00297 P001.0481;01117 P001.0531;01459 P002.0684;02046 P001.0532;02289 P002.0685;02560 P001.0533;02801 P001.0528;03106 P001.0534;03352 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-210635) 33554432, degreeTerms% "00292 1;00293 -1;01966 -1;02432 -1;02736 -1;02942 -1;02560 -1;02801 -1;03106 -1;03352 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00293 P001.0481;01966 P001.0537;02432 P001.0527;02560 P001.0533;02801 P001.0528;02736 P001.0536;02942 P001.0529;03106 P001.0534;03352 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-499573) 33554432, degreeTerms% "01177 1;01182 -1;04003 -1;04278 -1;05268 -1;05911 -1;05587 -1;06514 -1;08397 -1;08975 -1;06193 -1;06639 -1;08843 -1;09053 -1;09672 -1;10253 -1;10661 -1;10896 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01182 P002.0680;04003 P002.0652;04278 P002.0653;05268 P002.0654;05911 P002.0655;05587 P002.0656;06514 P002.0657;08397 P002.0658;08975 P002.0659;06193 P002.0660;06639 P002.0661;08843 P002.0662;09053 P002.0663;09672 P002.0686;10253 P002.0687;10661 P002.0666;10896 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (269941) 33554432, degreeTerms% "01177 1;01181 -1;04054 -1;04278 -1;05372 -1;05911 -1;06111 -1;06514 -1;08718 -1;08975 -1;05670 -1;06639 -1;08443 -1;09053 -1;09737 -1;10253 -1;10709 -1;10896 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01181 P002.0680;04054 P002.0681;04278 P002.0653;05372 P002.0669;05911 P002.0655;06111 P002.0677;06514 P002.0657;08718 P002.0671;08975 P002.0659;05670 P002.0682;06639 P002.0661;08443 P002.0673;09053 P002.0663;09737 P002.0679;10253 P002.0687;10709 P002.0675;10896 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-305181) 33554432, degreeTerms% "01177 1;01180 -1;04908 -1;05268 -1;05372 -1;05911 -1;08233 -1;08397 -1;08718 -1;08975 -1;08299 -1;08843 -1;08443 -1;09053 -1;10378 -1;10661 -1;10709 -1;10896 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01180 P002.0680;04908 P002.0690;05268 P002.0654;05372 P002.0669;05911 P002.0655;08233 P002.0689;08397 P002.0658;08718 P002.0671;08975 P002.0659;08299 P002.0691;08843 P002.0662;08443 P002.0673;09053 P002.0663;10378 P002.0674;10661 P002.0666;10709 P002.0675;10896 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1109465) 33554432, degreeTerms% "01177 1;01179 -1;05114 -1;05587 -1;06111 -1;06514 -1;08233 -1;08397 -1;08718 -1;08975 -1;09580 -1;09672 -1;09737 -1;10253 -1;10378 -1;10661 -1;10709 -1;10896 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01179 P002.0680;05114 P002.0676;05587 P002.0656;06111 P002.0677;06514 P002.0657;08233 P002.0689;08397 P002.0658;08718 P002.0671;08975 P002.0659;09580 P002.0678;09672 P002.0686;09737 P002.0679;10253 P002.0687;10378 P002.0674;10661 P002.0666;10709 P002.0675;10896 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (439999) 67108864, degreeTerms% "01177 1;01178 -1;05210 -1;06193 -1;05670 -1;06639 -1;08299 -1;08843 -1;08443 -1;09053 -1;09580 -1;09672 -1;09737 -1;10253 -1;10378 -1;10661 -1;10709 -1;10896 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01178 P002.0680;05210 P002.0683;06193 P002.0660;05670 P002.0682;06639 P002.0661;08299 P002.0691;08843 P002.0662;08443 P002.0673;09053 P002.0663;09580 P002.0678;09672 P002.0686;09737 P002.0679;10253 P002.0687;10378 P002.0674;10661 P002.0666;10709 P002.0675;10896 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-192415) 16777216, degreeTerms% "00880 1;00889 -1;03836 -1;04154 -1;04129 -1;04644 -1;04854 -2;05744 -2;05688 -2;06858 -2;07327 -1;07952 -1;07913 -1;08159 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00889 P001.0523;03836 P001.0538;04129 P005.1679;04154 P001.0540;04644 P005.1680;04854 P001.0542;05688 P001.0543;05744 P001.0544;06858 P001.0545;04854 P001.0546;05688 P001.0547;05744 P001.0548;06858 P001.0549;07327 P001.0550;07913 P001.0551;07952 P001.0552;08159 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2162909) 67108864, degreeTerms% "00880 1;00882 -1;04002 -1;04154 -1;04563 -1;04644 -1;05586 -2;05744 -2;06658 -2;06858 -2;07752 -1;07952 -1;08069 -1;08159 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00882 P001.0523;04002 P001.0562;04154 P001.0540;04563 P001.0555;04644 P005.1680;05586 P001.0563;05744 P001.0544;06658 P001.0557;06858 P001.0545;05586 P001.0564;05744 P001.0548;06658 P001.0559;06858 P001.0549;07752 P001.0565;07952 P001.0552;08069 P001.0561;08159 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (312853) 67108864, degreeTerms% "00880 1;00885 -1;03970 -1;04129 -1;04563 -1;04644 -1;05492 -2;05688 -2;06658 -2;06858 -2;07713 -1;07913 -1;08069 -1;08159 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00885 P001.0523;03970 P001.0554;04129 P005.1679;04563 P001.0555;04644 P005.1680;05492 P001.0556;05688 P001.0543;06658 P001.0557;06858 P001.0545;05492 P001.0558;05688 P001.0547;06658 P001.0559;06858 P001.0549;07713 P001.0560;07913 P001.0551;08069 P001.0561;08159 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (31313) 8388608, degreeTerms% "00880 1;00881 -1;04785 -1;04854 -1;05586 -1;05744 -1;05492 -1;05688 -1;06658 -1;06858 -1;07217 -1;07327 -1;07752 -1;07952 -1;07713 -1;07913 -1;08069 -1;08159 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00881 P001.0566;04785 P001.0567;04854 P001.0542;05492 P001.0556;05688 P001.0543;05586 P001.0563;05744 P001.0544;06658 P001.0557;06858 P001.0545;07217 P001.0568;07327 P001.0550;07713 P001.0560;07913 P001.0551;07752 P001.0565;07952 P001.0552;08069 P001.0561;08159 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (31313) 8388608, degreeTerms% "00880 1;00881 -1;04785 -1;04854 -1;05586 -1;05744 -1;05492 -1;05688 -1;06658 -1;06858 -1;07217 -1;07327 -1;07752 -1;07952 -1;07713 -1;07913 -1;08069 -1;08159 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1148507) 67108864, degreeTerms% "03998 1;04003 -1;15980 -1;16051 -1;16311 -1;16491 -1;16360 -1;16594 -1;17706 -1;17832 -1;16758 -2;16993 -2;18172 -2;18576 -2;18261 -2;18688 -2;19162 -2;19681 -2;19431 -1;19501 -1;20079 -1;20399 -1;20181 -1;20449 -1;20539 -1;20645 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04003 P002.0652;15980 P005.1612;16051 P005.1613;16311 P005.1614;16491 P005.1615;16360 P005.1616;16594 P005.1617;17706 P005.1618;17832 P005.1619;16758 P005.1620;16993 P005.1621;18172 P005.1622;18576 P005.1623;18261 P005.1681;18688 P005.1682;19162 P005.1626;19681 P005.1627;16758 P005.1628;16993 P005.1629;18172 P005.1630;18576 P005.1631;18261 P005.1683;18688 P005.1684;19162 P005.1634;19681 P005.1635;19431 P005.1636;19501 P005.1637;20079 P005.1638;20399 P005.1639;20181 P005.1640;20449 P005.1641;20539 P005.1642;20645 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-216397) 16777216, degreeTerms% "03998 1;04002 -1;16025 -1;16051 -1;16444 -1;16491 -1;16533 -1;16594 -1;17794 -1;17832 -1;16924 -2;16993 -2;18476 -2;18576 -2;18650 -2;18688 -2;19615 -2;19681 -2;19013 -1;19501 -1;20370 -1;20399 -1;20422 -1;20449 -1;20587 -1;20645 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04002 P002.0652;16025 P005.1644;16051 P005.1613;16444 P005.1645;16491 P005.1615;16533 P005.1646;16594 P005.1617;17794 P005.1647;17832 P005.1619;16924 P005.1648;16993 P005.1621;18476 P005.1649;18576 P005.1623;18650 P005.1650;18688 P005.1682;19615 P005.1651;19681 P005.1627;16924 P005.1652;16993 P005.1629;18476 P005.1653;18576 P005.1631;18650 P005.1654;18688 P005.1684;19615 P005.1655;19681 P005.1635;19013 P005.1656;19501 P005.1637;20370 P005.1657;20399 P005.1639;20422 P005.1658;20449 P005.1641;20587 P005.1659;20645 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-185849) 33554432, degreeTerms% "03998 1;04001 -1;16230 -1;16311 -1;16444 -1;16491 -1;17679 -1;17706 -1;17794 -1;17832 -1;18091 -2;18172 -2;18476 -2;18576 -2;19107 -2;19162 -2;19615 -2;19681 -2;20040 -1;20079 -1;20370 -1;20399 -1;20491 -1;20539 -1;20587 -1;20645 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04001 P002.0652;16230 P005.1685;16311 P005.1614;16444 P005.1645;16491 P005.1615;17679 P005.1686;17706 P005.1618;17794 P005.1647;17832 P005.1619;18091 P005.1662;18172 P005.1622;18476 P005.1649;18576 P005.1623;19107 P005.1663;19162 P005.1626;19615 P005.1651;19681 P005.1627;18091 P005.1664;18172 P005.1630;18476 P005.1653;18576 P005.1631;19107 P005.1665;19162 P005.1634;19615 P005.1655;19681 P005.1635;20040 P005.1666;20079 P005.1638;20370 P005.1657;20399 P005.1639;20491 P005.1667;20539 P005.1642;20587 P005.1659;20645 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-76081) 8388608, degreeTerms% "03998 1;04000 -1;16288 -1;16360 -1;16533 -1;16594 -1;17679 -1;17706 -1;17794 -1;17832 -1;18231 -2;18261 -2;18650 -2;18688 -2;19107 -2;19162 -2;19615 -2;19681 -2;20142 -1;20181 -1;20422 -1;20449 -1;20491 -1;20539 -1;20587 -1;20645 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04000 P002.0652;16288 P005.1668;16360 P005.1616;16533 P005.1646;16594 P005.1617;17679 P005.1686;17706 P005.1618;17794 P005.1647;17832 P005.1619;18231 P005.1669;18261 P005.1681;18650 P005.1650;18688 P005.1682;19107 P005.1663;19162 P005.1626;19615 P005.1651;19681 P005.1627;18231 P005.1670;18261 P005.1683;18650 P005.1654;18688 P005.1684;19107 P005.1665;19162 P005.1634;19615 P005.1655;19681 P005.1635;20142 P005.1671;20181 P005.1640;20422 P005.1658;20449 P005.1641;20491 P005.1667;20539 P005.1642;20587 P005.1659;20645 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (282267) 67108864, degreeTerms% "03998 1;03999 -1;16707 -1;16758 -1;16924 -1;16993 -1;18091 -1;18172 -1;18476 -1;18576 -1;18231 -1;18261 -1;18650 -1;18688 -1;19107 -1;19162 -1;19615 -1;19681 -1;18958 -1;19431 -1;19013 -1;19501 -1;20040 -1;20079 -1;20370 -1;20399 -1;20142 -1;20181 -1;20422 -1;20449 -1;20491 -1;20539 -1;20587 -1;20645 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03999 P005.1672;16707 P005.1673;16758 P005.1620;16924 P005.1648;16993 P005.1621;18091 P005.1662;18172 P005.1622;18476 P005.1649;18576 P005.1623;18231 P005.1669;18261 P005.1681;18650 P005.1650;18688 P005.1682;19107 P005.1663;19162 P005.1626;19615 P005.1651;19681 P005.1627;18958 P005.1674;19431 P005.1636;19013 P005.1656;19501 P005.1637;20040 P005.1666;20079 P005.1638;20370 P005.1657;20399 P005.1639;20142 P005.1671;20181 P005.1640;20422 P005.1658;20449 P005.1641;20491 P005.1667;20539 P005.1642;20587 P005.1659;20645 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (282267) 67108864, degreeTerms% "03998 1;03999 -1;16707 -1;16758 -1;16924 -1;16993 -1;18091 -1;18172 -1;18476 -1;18576 -1;18231 -1;18261 -1;18650 -1;18688 -1;19107 -1;19162 -1;19615 -1;19681 -1;18958 -1;19431 -1;19013 -1;19501 -1;20040 -1;20079 -1;20370 -1;20399 -1;20142 -1;20181 -1;20422 -1;20449 -1;20491 -1;20539 -1;20587 -1;20645 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (68419) 8388608, degreeTerms% "00351 1;00360 -1;00922 -1;01576 -1;01496 -1;02321 -1;02446 -1;02956 -1;02835 -1;03389 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00360 P001.0481;00922 P001.0523;01496 P002.0684;01576 P001.0525;02321 P002.0685;02446 P001.0527;02835 P001.0528;02956 P001.0529;03389 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-584909) 67108864, degreeTerms% "00351 1;00353 -1;01202 -1;01576 -1;02083 -1;02321 -1;02660 -1;02956 -1;03143 -1;03389 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00353 P001.0481;01202 P001.0535;01576 P001.0525;02083 P001.0532;02321 P002.0685;02660 P001.0536;02956 P001.0529;03143 P001.0534;03389 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-367493) 16777216, degreeTerms% "00351 1;00356 -1;01159 -1;01496 -1;02083 -1;02321 -1;02581 -1;02835 -1;03143 -1;03389 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00356 P001.0481;01159 P001.0572;01496 P002.0684;02083 P001.0532;02321 P002.0685;02581 P001.0573;02835 P001.0528;03143 P001.0534;03389 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (26879) 16777216, degreeTerms% "00351 1;00352 -1;01876 -1;02446 -1;02660 -1;02956 -1;02581 -1;02835 -1;03143 -1;03389 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00352 P001.0481;01876 P001.0537;02446 P001.0527;02581 P001.0573;02835 P001.0528;02660 P001.0536;02956 P001.0529;03143 P001.0534;03389 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-269565) 33554432, degreeTerms% "01198 1;01203 -1;04010 -1;04291 -1;05282 -1;05924 -1;05594 -1;06521 -1;08403 -1;08981 -1;06180 -1;06625 -1;08850 -1;09060 -1;09677 -1;10258 -1;10668 -1;10903 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01203 P002.0680;04010 P002.0652;04291 P002.0653;05282 P002.0654;05924 P002.0655;05594 P002.0656;06521 P002.0657;08403 P002.0658;08981 P002.0659;06180 P002.0660;06625 P002.0661;08850 P002.0662;09060 P002.0663;09677 P002.0664;10258 P002.0665;10668 P002.0666;10903 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2299) 1048576, degreeTerms% "01198 1;01202 -1;04060 -1;04291 -1;05379 -1;05924 -1;06117 -1;06521 -1;08725 -1;08981 -1;05656 -1;06625 -1;08450 -1;09060 -1;09718 -1;10258 -1;10716 -1;10903 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01202 P002.0680;04060 P002.0681;04291 P002.0653;05379 P002.0669;05924 P002.0655;06117 P002.0677;06521 P002.0657;08725 P002.0671;08981 P002.0659;05656 P002.0682;06625 P002.0661;08450 P002.0673;09060 P002.0663;09718 P002.0679;10258 P002.0665;10716 P002.0675;10903 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-162655) 4194304, degreeTerms% "01198 1;01201 -1;04920 -1;05282 -1;05379 -1;05924 -1;08245 -1;08403 -1;08725 -1;08981 -1;08306 -1;08850 -1;08450 -1;09060 -1;10385 -1;10668 -1;10716 -1;10903 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01201 P002.0680;04920 P002.0688;05282 P002.0654;05379 P002.0669;05924 P002.0655;08245 P002.0689;08403 P002.0658;08725 P002.0671;08981 P002.0659;08306 P002.0672;08850 P002.0662;08450 P002.0673;09060 P002.0663;10385 P002.0674;10668 P002.0666;10716 P002.0675;10903 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-589683) 33554432, degreeTerms% "01198 1;01200 -1;05121 -1;05594 -1;06117 -1;06521 -1;08245 -1;08403 -1;08725 -1;08981 -1;09547 -1;09677 -1;09718 -1;10258 -1;10385 -1;10668 -1;10716 -1;10903 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01200 P002.0680;05121 P002.0676;05594 P002.0656;06117 P002.0677;06521 P002.0657;08245 P002.0689;08403 P002.0658;08725 P002.0671;08981 P002.0659;09547 P002.0678;09677 P002.0664;09718 P002.0679;10258 P002.0665;10385 P002.0674;10668 P002.0666;10716 P002.0675;10903 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (668127) 67108864, degreeTerms% "01198 1;01199 -1;05189 -1;06180 -1;05656 -1;06625 -1;08306 -1;08850 -1;08450 -1;09060 -1;09547 -1;09677 -1;09718 -1;10258 -1;10385 -1;10668 -1;10716 -1;10903 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01199 P002.0680;05189 P002.0683;06180 P002.0660;05656 P002.0682;06625 P002.0661;08306 P002.0672;08850 P002.0662;08450 P002.0673;09060 P002.0663;09547 P002.0678;09677 P002.0664;09718 P002.0679;10258 P002.0665;10385 P002.0674;10668 P002.0666;10716 P002.0675;10903 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-626613) 67108864, degreeTerms% "00910 1;00922 -1;03846 -1;04166 -1;04141 -1;04655 -1;04860 -1;05750 -1;05700 -1;06871 -1;04870 -1;05756 -1;05714 -1;06878 -1;07339 -1;07959 -1;07926 -1;08171 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00922 P001.0523;03846 P001.0538;04141 P005.1679;04166 P001.0540;04655 P005.1680;04860 P001.0542;05700 P001.0543;05750 P001.0544;06871 P001.0545;04870 P001.0546;05714 P001.0547;05756 P001.0548;06878 P001.0549;07339 P001.0550;07926 P001.0551;07959 P001.0552;08171 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-477625) 67108864, degreeTerms% "00910 1;00913 -1;04009 -1;04166 -1;04575 -1;04655 -1;05551 -1;05750 -1;06671 -1;06871 -1;05593 -1;05756 -1;06678 -1;06878 -1;07759 -1;07959 -1;08081 -1;08171 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00913 P001.0523;04009 P001.0562;04166 P001.0540;04575 P001.0555;04655 P005.1680;05551 P001.0563;05750 P001.0544;06671 P001.0557;06871 P001.0545;05593 P001.0564;05756 P001.0548;06678 P001.0559;06878 P001.0549;07759 P001.0565;07959 P001.0552;08081 P001.0561;08171 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-391) 8388608, degreeTerms% "00910 1;00917 -1;03983 -1;04141 -1;04575 -1;04655 -1;05499 -1;05700 -1;06671 -1;06871 -1;05513 -1;05714 -1;06678 -1;06878 -1;07726 -1;07926 -1;08081 -1;08171 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00917 P001.0523;03983 P001.0554;04141 P005.1679;04575 P001.0555;04655 P005.1680;05499 P001.0556;05700 P001.0543;06671 P001.0557;06871 P001.0545;05513 P001.0558;05714 P001.0547;06678 P001.0559;06878 P001.0549;07726 P001.0560;07926 P001.0551;08081 P001.0561;08171 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (918949) 67108864, degreeTerms% "00910 1;00912 -1;04760 -1;04860 -1;05551 -1;05750 -1;05499 -1;05700 -1;06671 -1;06871 -1;07229 -1;07339 -1;07759 -1;07959 -1;07726 -1;07926 -1;08081 -1;08171 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00912 P001.0523;04760 P001.0567;04860 P001.0542;05499 P001.0556;05700 P001.0543;05551 P001.0563;05750 P001.0544;06671 P001.0557;06871 P001.0545;07229 P001.0568;07339 P001.0550;07726 P001.0560;07926 P001.0551;07759 P001.0565;07959 P001.0552;08081 P001.0561;08171 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02288
end
