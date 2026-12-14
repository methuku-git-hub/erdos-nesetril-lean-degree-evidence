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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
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
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-28061) 8388608, degreeTerms% "00910 1;00911 -1;04798 -1;04870 -1;05593 -1;05756 -1;05513 -1;05714 -1;06678 -1;06878 -1;07229 -1;07339 -1;07759 -1;07959 -1;07726 -1;07926 -1;08081 -1;08171 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00911 P001.0523;04798 P001.0579;04870 P001.0546;05513 P001.0558;05714 P001.0547;05593 P001.0564;05756 P001.0548;06678 P001.0559;06878 P001.0549;07229 P001.0568;07339 P001.0550;07726 P001.0560;07926 P001.0551;07759 P001.0565;07959 P001.0552;08081 P001.0561;08171 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-157545) 33554432, degreeTerms% "04004 1;04010 -1;15981 -1;16053 -1;16313 -1;16493 -1;16361 -1;16595 -1;17707 -1;17833 -1;16753 -1;16987 -1;18173 -1;18577 -1;18262 -1;18689 -1;19163 -1;19682 -1;16759 -1;16994 -1;18174 -1;18578 -1;18263 -1;18690 -1;19164 -1;19683 -1;19428 -1;19498 -1;20080 -1;20400 -1;20182 -1;20450 -1;20540 -1;20646 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04010 P002.0652;15981 P005.1612;16053 P005.1613;16313 P005.1614;16493 P005.1615;16361 P005.1616;16595 P005.1617;17707 P005.1618;17833 P005.1619;16753 P005.1620;16987 P005.1621;18173 P005.1622;18577 P005.1623;18262 P005.1624;18689 P005.1625;19163 P005.1626;19682 P005.1627;16759 P005.1628;16994 P005.1629;18174 P005.1630;18578 P005.1631;18263 P005.1683;18690 P005.1684;19164 P005.1634;19683 P005.1635;19428 P005.1636;19498 P005.1637;20080 P005.1638;20400 P005.1639;20182 P005.1640;20450 P005.1641;20540 P005.1642;20646 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (90379) 67108864, degreeTerms% "04004 1;04009 -1;16026 -1;16053 -1;16445 -1;16493 -1;16534 -1;16595 -1;17795 -1;17833 -1;16918 -1;16987 -1;18477 -1;18577 -1;18643 -1;18689 -1;19616 -1;19682 -1;16925 -1;16994 -1;18478 -1;18578 -1;18651 -1;18690 -1;19617 -1;19683 -1;19010 -1;19498 -1;20371 -1;20400 -1;20423 -1;20450 -1;20588 -1;20646 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04009 P002.0652;16026 P005.1644;16053 P005.1613;16445 P005.1645;16493 P005.1615;16534 P005.1646;16595 P005.1617;17795 P005.1647;17833 P005.1619;16918 P005.1648;16987 P005.1621;18477 P005.1649;18577 P005.1623;18643 P005.1650;18689 P005.1625;19616 P005.1651;19682 P005.1627;16925 P005.1652;16994 P005.1629;18478 P005.1653;18578 P005.1631;18651 P005.1654;18690 P005.1684;19617 P005.1655;19683 P005.1635;19010 P005.1656;19498 P005.1637;20371 P005.1657;20400 P005.1639;20423 P005.1658;20450 P005.1641;20588 P005.1659;20646 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-559451) 33554432, degreeTerms% "04004 1;04008 -1;16232 -1;16313 -1;16445 -1;16493 -1;17681 -1;17707 -1;17795 -1;17833 -1;18092 -1;18173 -1;18477 -1;18577 -1;19108 -1;19163 -1;19616 -1;19682 -1;18093 -1;18174 -1;18478 -1;18578 -1;19109 -1;19164 -1;19617 -1;19683 -1;20041 -1;20080 -1;20371 -1;20400 -1;20492 -1;20540 -1;20588 -1;20646 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04008 P002.0652;16232 P005.1685;16313 P005.1614;16445 P005.1645;16493 P005.1615;17681 P005.1686;17707 P005.1618;17795 P005.1647;17833 P005.1619;18092 P005.1662;18173 P005.1622;18477 P005.1649;18577 P005.1623;19108 P005.1663;19163 P005.1626;19616 P005.1651;19682 P005.1627;18093 P005.1664;18174 P005.1630;18478 P005.1653;18578 P005.1631;19109 P005.1665;19164 P005.1634;19617 P005.1655;19683 P005.1635;20041 P005.1666;20080 P005.1638;20371 P005.1657;20400 P005.1639;20492 P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-322471) 33554432, degreeTerms% "04004 1;04007 -1;16289 -1;16361 -1;16534 -1;16595 -1;17681 -1;17707 -1;17795 -1;17833 -1;18225 -1;18262 -1;18643 -1;18689 -1;19108 -1;19163 -1;19616 -1;19682 -1;18232 -1;18263 -1;18651 -1;18690 -1;19109 -1;19164 -1;19617 -1;19683 -1;20143 -1;20182 -1;20423 -1;20450 -1;20492 -1;20540 -1;20588 -1;20646 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04007 P002.0652;16289 P005.1668;16361 P005.1616;16534 P005.1646;16595 P005.1617;17681 P005.1686;17707 P005.1618;17795 P005.1647;17833 P005.1619;18225 P005.1669;18262 P005.1624;18643 P005.1650;18689 P005.1625;19108 P005.1663;19163 P005.1626;19616 P005.1651;19682 P005.1627;18232 P005.1670;18263 P005.1683;18651 P005.1654;18690 P005.1684;19109 P005.1665;19164 P005.1634;19617 P005.1655;19683 P005.1635;20143 P005.1671;20182 P005.1640;20423 P005.1658;20450 P005.1641;20492 P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-849271) 33554432, degreeTerms% "04004 1;04006 -1;16702 -1;16753 -1;16918 -1;16987 -1;18092 -1;18173 -1;18477 -1;18577 -1;18225 -1;18262 -1;18643 -1;18689 -1;19108 -1;19163 -1;19616 -1;19682 -1;18955 -1;19428 -1;19010 -1;19498 -1;20041 -1;20080 -1;20371 -1;20400 -1;20143 -1;20182 -1;20423 -1;20450 -1;20492 -1;20540 -1;20588 -1;20646 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04006 P002.0652;16702 P005.1673;16753 P005.1620;16918 P005.1648;16987 P005.1621;18092 P005.1662;18173 P005.1622;18477 P005.1649;18577 P005.1623;18225 P005.1669;18262 P005.1624;18643 P005.1650;18689 P005.1625;19108 P005.1663;19163 P005.1626;19616 P005.1651;19682 P005.1627;18955 P005.1674;19428 P005.1636;19010 P005.1656;19498 P005.1637;20041 P005.1666;20080 P005.1638;20371 P005.1657;20400 P005.1639;20143 P005.1671;20182 P005.1640;20423 P005.1658;20450 P005.1641;20492 P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04004 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-354271) 67108864, degreeTerms% "04004 1;04005 -1;16708 -1;16759 -1;16925 -1;16994 -1;18093 -1;18174 -1;18478 -1;18578 -1;18232 -1;18263 -1;18651 -1;18690 -1;19109 -1;19164 -1;19617 -1;19683 -1;18955 -1;19428 -1;19010 -1;19498 -1;20041 -1;20080 -1;20371 -1;20400 -1;20143 -1;20182 -1;20423 -1;20450 -1;20492 -1;20540 -1;20588 -1;20646 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04005 P002.0652;16708 P005.1675;16759 P005.1628;16925 P005.1652;16994 P005.1629;18093 P005.1664;18174 P005.1630;18478 P005.1653;18578 P005.1631;18232 P005.1670;18263 P005.1683;18651 P005.1654;18690 P005.1684;19109 P005.1665;19164 P005.1634;19617 P005.1655;19683 P005.1635;18955 P005.1674;19428 P005.1636;19010 P005.1656;19498 P005.1637;20041 P005.1666;20080 P005.1638;20371 P005.1657;20400 P005.1639;20143 P005.1671;20182 P005.1640;20423 P005.1658;20450 P005.1641;20492 P005.1667;20540 P005.1642;20588 P005.1659;20646 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.DegreeTransfer.Extensions.x4_123_5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00097 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (270851) 16777216, degreeTerms% "00097 1;00098 -1;00395 -1;00657 -1;00558 -1;00705 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00098 P001.0443;00395 P001.0483;00558 P001.0482;00657 P001.0479;00705 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00097 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (18789) 16777216, degreeTerms% "00097 1;00099 -1;00388 -1;00657 -1;00555 -1;00705 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00099 P001.0443;00388 P001.0477;00555 P001.0478;00657 P001.0479;00705 P001.0480"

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00097 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1100527) 67108864, degreeTerms% "00097 1;00105 -1;00316 -1;00558 -1;00555 -1;00705 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00105 P001.0443;00316 P001.0481;00555 P001.0478;00558 P001.0482;00705 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-654281) 67108864, degreeTerms% "00370 1;00372 -1;01215 -1;01592 -1;02095 -1;02333 -1;02749 -1;03009 -1;03202 -1;03448 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00372 P001.0481;01215 P001.0535;01592 P001.0525;02095 P001.0532;02333 P001.0526;02749 P001.0536;03009 P001.0529;03202 P001.0534;03448 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-12893) 2097152, degreeTerms% "00370 1;00388 -1;00931 -1;01592 -1;01508 -1;02333 -1;02463 -1;03009 -1;02884 -1;03448 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00388 P001.0481;00931 P001.0523;01508 P001.0524;01592 P001.0525;02333 P001.0526;02463 P001.0527;02884 P001.0528;03009 P001.0529;03448 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (786079) 33554432, degreeTerms% "00370 1;00378 -1;01129 -1;02095 -1;01508 -1;02333 -1;02588 -1;03202 -1;02884 -1;03448 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00378 P001.0481;01129 P001.0531;01508 P001.0524;02095 P001.0532;02333 P001.0526;02588 P001.0533;02884 P001.0528;03202 P001.0534;03448 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00370 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-34961) 67108864, degreeTerms% "00370 1;00371 -1;01996 -1;02749 -1;02463 -1;03009 -1;02588 -1;03202 -1;02884 -1;03448 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00371 P001.0481;01996 P001.0537;02463 P001.0527;02588 P001.0533;02884 P001.0528;02749 P001.0536;03009 P001.0529;03202 P001.0534;03448 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-420755) 33554432, degreeTerms% "00386 1;00395 -1;00938 -1;01597 -1;01517 -1;02342 -1;02473 -1;03018 -1;02898 -1;03460 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00395 P001.0481;00938 P001.0523;01517 P001.0524;01597 P001.0525;02342 P001.0526;02473 P001.0527;02898 P001.0528;03018 P001.0529;03460 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-873411) 33554432, degreeTerms% "00386 1;00388 -1;01216 -1;01597 -1;02104 -1;02342 -1;02750 -1;03018 -1;03214 -1;03460 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00388 P001.0481;01216 P001.0535;01597 P001.0525;02104 P001.0532;02342 P001.0526;02750 P001.0536;03018 P001.0529;03214 P001.0534;03460 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1377197) 67108864, degreeTerms% "00386 1;00391 -1;01133 -1;01517 -1;02104 -1;02342 -1;02597 -1;02898 -1;03214 -1;03460 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00391 P001.0481;01133 P001.0531;01517 P001.0524;02104 P001.0532;02342 P001.0526;02597 P001.0533;02898 P001.0528;03214 P001.0534;03460 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00386 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (14401) 67108864, degreeTerms% "00386 1;00387 -1;02003 -1;02473 -1;02750 -1;03018 -1;02597 -1;02898 -1;03214 -1;03460 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00387 P001.0481;02003 P001.0537;02473 P001.0527;02597 P001.0533;02898 P001.0528;02750 P001.0536;03018 P001.0529;03214 P001.0534;03460 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-303035) 67108864, degreeTerms% "01211 1;01215 -1;04016 -1;04296 -1;05289 -1;05929 -1;05608 -1;06542 -1;08410 -1;08994 -1;06129 -1;06541 -1;08738 -1;08993 -1;09705 -1;10274 -1;10675 -1;10908 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01215 P002.0680;04016 P002.0681;04296 P002.0653;05289 P002.0669;05929 P002.0655;06129 P002.0677;06541 P002.0657;08738 P002.0671;08993 P002.0659;05608 P002.0682;06542 P002.0661;08410 P002.0673;08994 P002.0663;09705 P002.0692;10274 P002.0687;10675 P002.0675;10908 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (505993) 33554432, degreeTerms% "01211 1;01216 -1;04015 -1;04296 -1;05288 -1;05929 -1;06130 -1;06542 -1;08739 -1;08994 -1;05607 -1;06541 -1;08409 -1;08993 -1;09703 -1;10274 -1;10674 -1;10908 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01216 P002.0651;04015 P002.0652;04296 P002.0653;05288 P002.0654;05929 P002.0655;05607 P002.0656;06541 P002.0657;08409 P002.0658;08993 P002.0659;06130 P002.0660;06542 P002.0661;08739 P002.0662;08994 P002.0663;09703 P002.0686;10274 P002.0687;10674 P002.0666;10908 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-61505) 16777216, degreeTerms% "01211 1;01214 -1;04912 -1;05289 -1;05288 -1;05929 -1;08252 -1;08410 -1;08739 -1;08994 -1;08249 -1;08738 -1;08409 -1;08993 -1;10390 -1;10675 -1;10674 -1;10908 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01214 P002.0680;04912 P002.0690;05288 P002.0654;05289 P002.0669;05929 P002.0655;08249 P002.0689;08409 P002.0658;08738 P002.0671;08993 P002.0659;08252 P002.0691;08739 P002.0662;08410 P002.0673;08994 P002.0663;10390 P002.0674;10674 P002.0666;10675 P002.0675;10908 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2379383) 67108864, degreeTerms% "01211 1;01212 -1;05142 -1;05608 -1;06130 -1;06542 -1;08252 -1;08410 -1;08739 -1;08994 -1;09585 -1;09705 -1;09703 -1;10274 -1;10390 -1;10675 -1;10674 -1;10908 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01212 P002.0680;05142 P002.0683;06130 P002.0660;05608 P002.0682;06542 P002.0661;08252 P002.0691;08739 P002.0662;08410 P002.0673;08994 P002.0663;09585 P002.0678;09703 P002.0686;09705 P002.0692;10274 P002.0687;10390 P002.0674;10674 P002.0666;10675 P002.0675;10908 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01211 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-201933) 33554432, degreeTerms% "01211 1;01213 -1;05140 -1;06129 -1;05607 -1;06541 -1;08249 -1;08738 -1;08409 -1;08993 -1;09585 -1;09705 -1;09703 -1;10274 -1;10390 -1;10675 -1;10674 -1;10908 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01213 P002.0680;05140 P002.0676;05607 P002.0656;06129 P002.0677;06541 P002.0657;08249 P002.0689;08409 P002.0658;08738 P002.0671;08993 P002.0659;09585 P002.0678;09703 P002.0686;09705 P002.0692;10274 P002.0687;10390 P002.0674;10674 P002.0666;10675 P002.0675;10908 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-59679) 16777216, degreeTerms% "00929 1;00938 -1;03851 -1;04172 -1;04147 -1;04661 -1;04876 -2;05777 -2;05728 -2;06906 -2;07352 -1;07978 -1;07945 -1;08193 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00938 P001.0523;03851 P001.0538;04147 P001.0539;04172 P001.0540;04661 P001.0541;04876 P001.0542;05728 P001.0543;05777 P001.0544;06906 P001.0545;04876 P001.0546;05728 P001.0547;05777 P001.0548;06906 P001.0549;07352 P001.0550;07945 P001.0551;07978 P001.0552;08193 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-504211) 67108864, degreeTerms% "00929 1;00931 -1;04015 -1;04172 -1;04581 -1;04661 -1;05607 -2;05777 -2;06706 -2;06906 -2;07778 -1;07978 -1;08103 -1;08193 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00931 P001.0523;04015 P001.0562;04172 P001.0540;04581 P001.0555;04661 P001.0541;05607 P001.0563;05777 P001.0544;06706 P001.0557;06906 P001.0545;05607 P001.0564;05777 P001.0548;06706 P001.0559;06906 P001.0549;07778 P001.0565;07978 P001.0552;08103 P001.0561;08193 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1473793) 67108864, degreeTerms% "00929 1;00934 -1;03989 -1;04147 -1;04581 -1;04661 -1;05527 -2;05728 -2;06706 -2;06906 -2;07745 -1;07945 -1;08103 -1;08193 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00934 P001.0523;03989 P001.0554;04147 P001.0539;04581 P001.0555;04661 P001.0541;05527 P001.0556;05728 P001.0543;06706 P001.0557;06906 P001.0545;05527 P001.0558;05728 P001.0547;06706 P001.0559;06906 P001.0549;07745 P001.0560;07945 P001.0551;08103 P001.0561;08193 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00929 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8475) 4194304, degreeTerms% "00929 1;00930 -1;04812 -1;04876 -1;05607 -1;05777 -1;05527 -1;05728 -1;06706 -1;06906 -1;07242 -1;07352 -1;07778 -1;07978 -1;07745 -1;07945 -1;08103 -1;08193 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00930 P001.0566;04812 P001.0567;04876 P001.0542;05527 P001.0556;05728 P001.0543;05607 P001.0563;05777 P001.0544;06706 P001.0557;06906 P001.0545;07242 P001.0568;07352 P001.0550;07745 P001.0560;07945 P001.0551;07778 P001.0565;07978 P001.0552;08103 P001.0561;08193 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (8475) 4194304, degreeTerms% "00929 1;00930 -1;04812 -1;04876 -1;05607 -1;05777 -1;05527 -1;05728 -1;06706 -1;06906 -1;07242 -1;07352 -1;07778 -1;07978 -1;07745 -1;07945 -1;08103 -1;08193 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-725113) 67108864, degreeTerms% "04011 1;04016 -1;15982 -1;16054 -1;16314 -1;16494 -1;16363 -1;16598 -1;17708 -1;17835 -1;16760 -2;16996 -2;18175 -2;18580 -2;18267 -2;18695 -2;19168 -2;19688 -2;19415 -1;19485 -1;20083 -1;20403 -1;20186 -1;20454 -1;20541 -1;20647 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04016 P002.0652;15982 P005.1612;16054 P005.1613;16314 P005.1614;16494 P005.1615;16363 P005.1616;16598 P005.1617;17708 P005.1618;17835 P005.1619;16760 P005.1620;16996 P005.1621;18175 P005.1622;18580 P005.1623;18267 P005.1681;18695 P005.1682;19168 P005.1626;19688 P005.1627;16760 P005.1628;16996 P005.1629;18175 P005.1630;18580 P005.1631;18267 P005.1683;18695 P005.1684;19168 P005.1634;19688 P005.1635;19415 P005.1636;19485 P005.1637;20083 P005.1638;20403 P005.1639;20186 P005.1640;20454 P005.1641;20541 P005.1642;20647 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-97305) 67108864, degreeTerms% "04011 1;04015 -1;16027 -1;16054 -1;16446 -1;16494 -1;16536 -1;16598 -1;17797 -1;17835 -1;16926 -2;16996 -2;18480 -2;18580 -2;18654 -2;18695 -2;19622 -2;19688 -2;19002 -1;19485 -1;20374 -1;20403 -1;20427 -1;20454 -1;20589 -1;20647 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04015 P002.0652;16027 P005.1644;16054 P005.1613;16446 P005.1645;16494 P005.1615;16536 P005.1646;16598 P005.1617;17797 P005.1647;17835 P005.1619;16926 P005.1648;16996 P005.1621;18480 P005.1649;18580 P005.1623;18654 P005.1650;18695 P005.1682;19622 P005.1651;19688 P005.1627;16926 P005.1652;16996 P005.1629;18480 P005.1653;18580 P005.1631;18654 P005.1654;18695 P005.1684;19622 P005.1655;19688 P005.1635;19002 P005.1656;19485 P005.1637;20374 P005.1657;20403 P005.1639;20427 P005.1658;20454 P005.1641;20589 P005.1659;20647 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (567905) 67108864, degreeTerms% "04011 1;04014 -1;16233 -1;16314 -1;16446 -1;16494 -1;17682 -1;17708 -1;17797 -1;17835 -1;18094 -2;18175 -2;18480 -2;18580 -2;19113 -2;19168 -2;19622 -2;19688 -2;20044 -1;20083 -1;20374 -1;20403 -1;20493 -1;20541 -1;20589 -1;20647 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04014 P002.0652;16233 P005.1685;16314 P005.1614;16446 P005.1645;16494 P005.1615;17682 P005.1686;17708 P005.1618;17797 P005.1647;17835 P005.1619;18094 P005.1662;18175 P005.1622;18480 P005.1649;18580 P005.1623;19113 P005.1663;19168 P005.1626;19622 P005.1651;19688 P005.1627;18094 P005.1664;18175 P005.1630;18480 P005.1653;18580 P005.1631;19113 P005.1665;19168 P005.1634;19622 P005.1655;19688 P005.1635;20044 P005.1666;20083 P005.1638;20374 P005.1657;20403 P005.1639;20493 P005.1667;20541 P005.1642;20589 P005.1659;20647 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (82703) 33554432, degreeTerms% "04011 1;04013 -1;16292 -1;16363 -1;16536 -1;16598 -1;17682 -1;17708 -1;17797 -1;17835 -1;18234 -2;18267 -2;18654 -2;18695 -2;19113 -2;19168 -2;19622 -2;19688 -2;20147 -1;20186 -1;20427 -1;20454 -1;20493 -1;20541 -1;20589 -1;20647 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04013 P002.0652;16292 P005.1668;16363 P005.1616;16536 P005.1646;16598 P005.1617;17682 P005.1686;17708 P005.1618;17797 P005.1647;17835 P005.1619;18234 P005.1669;18267 P005.1681;18654 P005.1650;18695 P005.1682;19113 P005.1663;19168 P005.1626;19622 P005.1651;19688 P005.1627;18234 P005.1670;18267 P005.1683;18654 P005.1654;18695 P005.1684;19113 P005.1665;19168 P005.1634;19622 P005.1655;19688 P005.1635;20147 P005.1671;20186 P005.1640;20427 P005.1658;20454 P005.1641;20493 P005.1667;20541 P005.1642;20589 P005.1659;20647 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1199) 8388608, degreeTerms% "04011 1;04012 -1;16709 -1;16760 -1;16926 -1;16996 -1;18094 -1;18175 -1;18480 -1;18580 -1;18234 -1;18267 -1;18654 -1;18695 -1;19113 -1;19168 -1;19622 -1;19688 -1;18947 -1;19415 -1;19002 -1;19485 -1;20044 -1;20083 -1;20374 -1;20403 -1;20147 -1;20186 -1;20427 -1;20454 -1;20493 -1;20541 -1;20589 -1;20647 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04012 P005.1672;16709 P005.1673;16760 P005.1620;16926 P005.1648;16996 P005.1621;18094 P005.1662;18175 P005.1622;18480 P005.1649;18580 P005.1623;18234 P005.1669;18267 P005.1681;18654 P005.1650;18695 P005.1682;19113 P005.1663;19168 P005.1626;19622 P005.1651;19688 P005.1627;18947 P005.1674;19415 P005.1636;19002 P005.1656;19485 P005.1637;20044 P005.1666;20083 P005.1638;20374 P005.1657;20403 P005.1639;20147 P005.1671;20186 P005.1640;20427 P005.1658;20454 P005.1641;20493 P005.1667;20541 P005.1642;20589 P005.1659;20647 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (1199) 8388608, degreeTerms% "04011 1;04012 -1;16709 -1;16760 -1;16926 -1;16996 -1;18094 -1;18175 -1;18480 -1;18580 -1;18234 -1;18267 -1;18654 -1;18695 -1;19113 -1;19168 -1;19622 -1;19688 -1;18947 -1;19415 -1;19002 -1;19485 -1;20044 -1;20083 -1;20374 -1;20403 -1;20147 -1;20186 -1;20427 -1;20454 -1;20493 -1;20541 -1;20589 -1;20647 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (725115) 16777216, degreeTerms% "00429 1;00431 -1;01237 -1;01650 -1;02174 -1;02381 -1;02689 -1;02993 -1;03251 -1;03497 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00431 P001.0481;01237 P001.0580;01650 P001.0525;02174 P001.0532;02381 P001.0526;02689 P001.0536;02993 P001.0570;03251 P001.0534;03497 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (789341) 67108864, degreeTerms% "00429 1;00440 -1;00978 -1;01650 -1;01645 -1;02381 -1;02482 -1;02993 -1;02981 -1;03497 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00440 P001.0481;00978 P001.0523;01645 P001.0524;01650 P001.0525;02381 P001.0526;02482 P001.0577;02981 P001.0528;02993 P001.0570;03497 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (6305057) 67108864, degreeTerms% "00429 1;00434 -1;01226 -1;02174 -1;01645 -1;02381 -1;02677 -1;03251 -1;02981 -1;03497 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00434 P001.0481;01226 P001.0531;01645 P001.0524;02174 P001.0532;02381 P001.0526;02677 P001.0573;02981 P001.0528;03251 P001.0534;03497 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (503377) 8388608, degreeTerms% "00429 1;00430 -1;01890 -1;02689 -1;02482 -1;02993 -1;02677 -1;03251 -1;02981 -1;03497 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00430 P001.0481;01890 P001.0537;02482 P001.0577;02677 P001.0573;02981 P001.0528;02689 P001.0536;02993 P001.0570;03251 P001.0534;03497 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-284055) 16777216, degreeTerms% "01232 1;01237 -1;04022 -1;04307 -1;05296 -1;05940 -1;05601 -1;06535 -1;08417 -1;09001 -1;06154 -1;06576 -1;08780 -1;09019 -1;09698 -1;10269 -1;10682 -1;10915 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01237 P002.0680;04022 P002.0652;04307 P002.0653;05296 P002.0654;05940 P002.0655;05601 P002.0656;06535 P002.0657;08417 P002.0658;09001 P002.0659;06154 P002.0660;06576 P002.0661;08780 P002.0662;09019 P002.0663;09698 P002.0686;10269 P002.0693;10682 P002.0666;10915 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-733249) 33554432, degreeTerms% "01232 1;01236 -1;04041 -1;04307 -1;05351 -1;05940 -1;06124 -1;06535 -1;08746 -1;09001 -1;05635 -1;06576 -1;08429 -1;09019 -1;09690 -1;10269 -1;10695 -1;10915 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01236 P002.0680;04041 P002.0681;04307 P002.0653;05351 P002.0669;05940 P002.0655;06124 P002.0677;06535 P002.0657;08746 P002.0671;09001 P002.0659;05635 P002.0682;06576 P002.0661;08429 P002.0673;09019 P002.0663;09690 P002.0679;10269 P002.0693;10695 P002.0675;10915 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3693815) 67108864, degreeTerms% "01232 1;01235 -1;04925 -1;05296 -1;05351 -1;05940 -1;08266 -1;08417 -1;08746 -1;09001 -1;08282 -1;08780 -1;08429 -1;09019 -1;10397 -1;10682 -1;10695 -1;10915 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01235 P002.0680;04925 P002.0690;05296 P002.0654;05351 P002.0669;05940 P002.0655;08266 P002.0689;08417 P002.0658;08746 P002.0671;09001 P002.0659;08282 P002.0691;08780 P002.0662;08429 P002.0673;09019 P002.0663;10397 P002.0674;10682 P002.0666;10695 P002.0675;10915 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-120367) 33554432, degreeTerms% "01232 1;01234 -1;05128 -1;05601 -1;06124 -1;06535 -1;08266 -1;08417 -1;08746 -1;09001 -1;09558 -1;09698 -1;09690 -1;10269 -1;10397 -1;10682 -1;10695 -1;10915 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01234 P002.0680;05128 P002.0676;05601 P002.0656;06124 P002.0677;06535 P002.0657;08266 P002.0689;08417 P002.0658;08746 P002.0671;09001 P002.0659;09558 P002.0694;09698 P002.0686;09690 P002.0679;10269 P002.0693;10397 P002.0674;10682 P002.0666;10695 P002.0675;10915 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01232 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-508257) 67108864, degreeTerms% "01232 1;01233 -1;05168 -1;06154 -1;05635 -1;06576 -1;08282 -1;08780 -1;08429 -1;09019 -1;09558 -1;09698 -1;09690 -1;10269 -1;10397 -1;10682 -1;10695 -1;10915 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01233 P002.0680;05168 P002.0683;06154 P002.0660;05635 P002.0682;06576 P002.0661;08282 P002.0691;08780 P002.0662;08429 P002.0673;09019 P002.0663;09558 P002.0694;09698 P002.0686;09690 P002.0679;10269 P002.0693;10397 P002.0674;10682 P002.0666;10695 P002.0675;10915 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1099347) 33554432, degreeTerms% "04017 1;04022 -1;15983 -1;16056 -1;16315 -1;16496 -1;16362 -1;16597 -1;17709 -1;17836 -1;16761 -2;16997 -2;18176 -2;18581 -2;18266 -2;18694 -2;19169 -2;19689 -2;19420 -1;19490 -1;20084 -1;20404 -1;20185 -1;20453 -1;20542 -1;20648 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04022 P002.0652;15983 P005.1612;16056 P005.1613;16315 P005.1614;16496 P005.1615;16362 P005.1616;16597 P005.1617;17709 P005.1618;17836 P005.1619;16761 P005.1620;16997 P005.1621;18176 P005.1622;18581 P005.1623;18266 P005.1681;18694 P005.1682;19169 P005.1626;19689 P005.1627;16761 P005.1628;16997 P005.1629;18176 P005.1630;18581 P005.1631;18266 P005.1683;18694 P005.1684;19169 P005.1634;19689 P005.1635;19420 P005.1636;19490 P005.1637;20084 P005.1638;20404 P005.1639;20185 P005.1640;20453 P005.1641;20542 P005.1642;20648 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (158975) 67108864, degreeTerms% "04017 1;04021 -1;16028 -1;16056 -1;16448 -1;16496 -1;16535 -1;16597 -1;17798 -1;17836 -1;16927 -2;16997 -2;18481 -2;18581 -2;18653 -2;18694 -2;19623 -2;19689 -2;19006 -1;19490 -1;20375 -1;20404 -1;20426 -1;20453 -1;20590 -1;20648 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04021 P002.0652;16028 P005.1644;16056 P005.1613;16448 P005.1645;16496 P005.1615;16535 P005.1646;16597 P005.1617;17798 P005.1647;17836 P005.1619;16927 P005.1648;16997 P005.1621;18481 P005.1649;18581 P005.1623;18653 P005.1650;18694 P005.1682;19623 P005.1651;19689 P005.1627;16927 P005.1652;16997 P005.1629;18481 P005.1653;18581 P005.1631;18653 P005.1654;18694 P005.1684;19623 P005.1655;19689 P005.1635;19006 P005.1656;19490 P005.1637;20375 P005.1657;20404 P005.1639;20426 P005.1658;20453 P005.1641;20590 P005.1659;20648 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1402609) 67108864, degreeTerms% "04017 1;04020 -1;16235 -1;16315 -1;16448 -1;16496 -1;17684 -1;17709 -1;17798 -1;17836 -1;18095 -2;18176 -2;18481 -2;18581 -2;19114 -2;19169 -2;19623 -2;19689 -2;20045 -1;20084 -1;20375 -1;20404 -1;20494 -1;20542 -1;20590 -1;20648 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04020 P002.0652;16235 P005.1685;16315 P005.1614;16448 P005.1645;16496 P005.1615;17684 P005.1686;17709 P005.1618;17798 P005.1647;17836 P005.1619;18095 P005.1662;18176 P005.1622;18481 P005.1649;18581 P005.1623;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18095 P005.1664;18176 P005.1630;18481 P005.1653;18581 P005.1631;19114 P005.1665;19169 P005.1634;19623 P005.1655;19689 P005.1635;20045 P005.1666;20084 P005.1638;20375 P005.1657;20404 P005.1639;20494 P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (858815) 67108864, degreeTerms% "04017 1;04019 -1;16290 -1;16362 -1;16535 -1;16597 -1;17684 -1;17709 -1;17798 -1;17836 -1;18233 -2;18266 -2;18653 -2;18694 -2;19114 -2;19169 -2;19623 -2;19689 -2;20146 -1;20185 -1;20426 -1;20453 -1;20494 -1;20542 -1;20590 -1;20648 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04019 P002.0652;16290 P005.1668;16362 P005.1616;16535 P005.1646;16597 P005.1617;17684 P005.1686;17709 P005.1618;17798 P005.1647;17836 P005.1619;18233 P005.1669;18266 P005.1681;18653 P005.1650;18694 P005.1682;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18233 P005.1670;18266 P005.1683;18653 P005.1654;18694 P005.1684;19114 P005.1665;19169 P005.1634;19623 P005.1655;19689 P005.1635;20146 P005.1671;20185 P005.1640;20426 P005.1658;20453 P005.1641;20494 P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2815049) 67108864, degreeTerms% "04017 1;04018 -1;16710 -1;16761 -1;16927 -1;16997 -1;18095 -1;18176 -1;18481 -1;18581 -1;18233 -1;18266 -1;18653 -1;18694 -1;19114 -1;19169 -1;19623 -1;19689 -1;18951 -1;19420 -1;19006 -1;19490 -1;20045 -1;20084 -1;20375 -1;20404 -1;20146 -1;20185 -1;20426 -1;20453 -1;20494 -1;20542 -1;20590 -1;20648 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04018 P005.1672;16710 P005.1673;16761 P005.1620;16927 P005.1648;16997 P005.1621;18095 P005.1662;18176 P005.1622;18481 P005.1649;18581 P005.1623;18233 P005.1669;18266 P005.1681;18653 P005.1650;18694 P005.1682;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18951 P005.1674;19420 P005.1636;19006 P005.1656;19490 P005.1637;20045 P005.1666;20084 P005.1638;20375 P005.1657;20404 P005.1639;20146 P005.1671;20185 P005.1640;20426 P005.1658;20453 P005.1641;20494 P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04017 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (2815049) 67108864, degreeTerms% "04017 1;04018 -1;16710 -1;16761 -1;16927 -1;16997 -1;18095 -1;18176 -1;18481 -1;18581 -1;18233 -1;18266 -1;18653 -1;18694 -1;19114 -1;19169 -1;19623 -1;19689 -1;18951 -1;19420 -1;19006 -1;19490 -1;20045 -1;20084 -1;20375 -1;20404 -1;20146 -1;20185 -1;20426 -1;20453 -1;20494 -1;20542 -1;20590 -1;20648 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04018 P005.1672;16710 P005.1673;16761 P005.1620;16927 P005.1648;16997 P005.1621;18095 P005.1662;18176 P005.1622;18481 P005.1649;18581 P005.1623;18233 P005.1669;18266 P005.1681;18653 P005.1650;18694 P005.1682;19114 P005.1663;19169 P005.1626;19623 P005.1651;19689 P005.1627;18951 P005.1674;19420 P005.1636;19006 P005.1656;19490 P005.1637;20045 P005.1666;20084 P005.1638;20375 P005.1657;20404 P005.1639;20146 P005.1671;20185 P005.1640;20426 P005.1658;20453 P005.1641;20494 P005.1667;20542 P005.1642;20590 P005.1659;20648 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-209603) 67108864, degreeTerms% "00414 1;00420 -1;00955 -1;01634 -1;01633 -1;02370 -1;02433 -1;02943 -1;02940 -1;03477 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00420 P001.0481;00955 P001.0523;01633 P002.0684;01634 P001.0525;02370 P002.0685;02433 P001.0577;02940 P001.0528;02943 P001.0570;03477 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (57507) 67108864, degreeTerms% "00414 1;00416 -1;01257 -1;01634 -1;02163 -1;02370 -1;02639 -1;02943 -1;03231 -1;03477 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00416 P001.0481;01257 P001.0535;01634 P001.0525;02163 P001.0532;02370 P002.0685;02639 P001.0536;02943 P001.0570;03231 P001.0534;03477 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (14473) 33554432, degreeTerms% "00414 1;00417 -1;01256 -1;01633 -1;02163 -1;02370 -1;02636 -1;02940 -1;03231 -1;03477 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00417 P001.0481;01256 P001.0572;01633 P002.0684;02163 P001.0532;02370 P002.0685;02636 P001.0573;02940 P001.0528;03231 P001.0534;03477 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00414 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-517595) 33554432, degreeTerms% "00414 1;00415 -1;01841 -1;02433 -1;02639 -1;02943 -1;02636 -1;02940 -1;03231 -1;03477 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00415 P001.0481;01841 P001.0537;02433 P001.0577;02636 P001.0573;02940 P001.0528;02639 P001.0536;02943 P001.0570;03231 P001.0534;03477 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-126815) 8388608, degreeTerms% "01253 1;01258 -1;04029 -1;04313 -1;05345 -1;05953 -1;05622 -1;06556 -1;08423 -1;09007 -1;06167 -1;06618 -1;08871 -1;09080 -1;09672 -1;10253 -1;10689 -1;10922 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01258 P002.0680;04029 P002.0652;04313 P002.0653;05345 P002.0654;05953 P002.0655;05622 P002.0656;06556 P002.0657;08423 P002.0658;09007 P002.0659;06167 P002.0660;06618 P002.0661;08871 P002.0662;09080 P002.0663;09672 P002.0664;10253 P002.0665;10689 P002.0666;10922 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1550407) 67108864, degreeTerms% "01253 1;01257 -1;04066 -1;04313 -1;05393 -1;05953 -1;06142 -1;06556 -1;08767 -1;09007 -1;05649 -1;06618 -1;08470 -1;09080 -1;09711 -1;10253 -1;10723 -1;10922 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01257 P002.0680;04066 P002.0681;04313 P002.0653;05393 P002.0669;05953 P002.0655;06142 P002.0677;06556 P002.0657;08767 P002.0671;09007 P002.0659;05649 P002.0682;06618 P002.0661;08470 P002.0673;09080 P002.0663;09711 P002.0679;10253 P002.0665;10723 P002.0675;10922 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-685763) 33554432, degreeTerms% "01253 1;01256 -1;04930 -1;05345 -1;05393 -1;05953 -1;08278 -1;08423 -1;08767 -1;09007 -1;08318 -1;08871 -1;08470 -1;09080 -1;10404 -1;10689 -1;10723 -1;10922 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01256 P002.0680;04930 P002.0668;05345 P002.0654;05393 P002.0669;05953 P002.0655;08278 P002.0670;08423 P002.0658;08767 P002.0671;09007 P002.0659;08318 P002.0672;08871 P002.0662;08470 P002.0673;09080 P002.0663;10404 P002.0674;10689 P002.0666;10723 P002.0675;10922 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (261701) 8388608, degreeTerms% "01253 1;01255 -1;05149 -1;05622 -1;06142 -1;06556 -1;08278 -1;08423 -1;08767 -1;09007 -1;09540 -1;09672 -1;09711 -1;10253 -1;10404 -1;10689 -1;10723 -1;10922 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01255 P002.0680;05149 P002.0676;05622 P002.0656;06142 P002.0677;06556 P002.0657;08278 P002.0670;08423 P002.0658;08767 P002.0671;09007 P002.0659;09540 P002.0678;09672 P002.0664;09711 P002.0679;10253 P002.0665;10404 P002.0674;10689 P002.0666;10723 P002.0675;10922 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01253 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (276255) 16777216, degreeTerms% "01253 1;01254 -1;05175 -1;06167 -1;05649 -1;06618 -1;08318 -1;08871 -1;08470 -1;09080 -1;09540 -1;09672 -1;09711 -1;10253 -1;10404 -1;10689 -1;10723 -1;10922 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01254 P002.0680;05175 P002.0683;06167 P002.0660;05649 P002.0682;06618 P002.0661;08318 P002.0672;08871 P002.0662;08470 P002.0673;09080 P002.0663;09540 P002.0678;09672 P002.0664;09711 P002.0679;10253 P002.0665;10404 P002.0674;10689 P002.0666;10723 P002.0675;10922 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-936341) 67108864, degreeTerms% "00947 1;00955 -1;03857 -1;04184 -1;04183 -1;04672 -1;04855 -1;05745 -1;05742 -1;06913 -1;04888 -1;05783 -1;05782 -1;06944 -1;07359 -1;07985 -1;07984 -1;08200 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00955 P001.0523;03857 P001.0538;04183 P005.1679;04184 P001.0540;04672 P005.1680;04855 P001.0578;05742 P001.0543;05745 P001.0574;06913 P001.0545;04888 P001.0546;05782 P001.0547;05783 P001.0548;06944 P001.0549;07359 P001.0550;07984 P001.0551;07985 P001.0552;08200 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-512899) 33554432, degreeTerms% "00947 1;00950 -1;04028 -1;04184 -1;04600 -1;04672 -1;05544 -1;05745 -1;06713 -1;06913 -1;05621 -1;05783 -1;06744 -1;06944 -1;07785 -1;07985 -1;08110 -1;08200 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00950 P001.0523;04028 P001.0562;04184 P001.0540;04600 P001.0555;04672 P005.1680;05544 P001.0563;05745 P001.0574;06713 P001.0557;06913 P001.0545;05621 P001.0564;05783 P001.0548;06744 P001.0559;06944 P001.0549;07785 P001.0565;07985 P001.0552;08110 P001.0561;08200 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (908263) 67108864, degreeTerms% "00947 1;00951 -1;04027 -1;04183 -1;04600 -1;04672 -1;05541 -1;05742 -1;06713 -1;06913 -1;05618 -1;05782 -1;06744 -1;06944 -1;07784 -1;07984 -1;08110 -1;08200 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00951 P001.0523;04027 P001.0554;04183 P005.1679;04600 P001.0555;04672 P005.1680;05541 P001.0556;05742 P001.0543;06713 P001.0557;06913 P001.0545;05618 P001.0558;05782 P001.0547;06744 P001.0559;06944 P001.0549;07784 P001.0560;07984 P001.0551;08110 P001.0561;08200 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (263781) 16777216, degreeTerms% "00947 1;00949 -1;04754 -1;04855 -1;05544 -1;05745 -1;05541 -1;05742 -1;06713 -1;06913 -1;07249 -1;07359 -1;07785 -1;07985 -1;07784 -1;07984 -1;08110 -1;08200 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00949 P001.0523;04754 P001.0567;04855 P001.0578;05541 P001.0556;05742 P001.0543;05544 P001.0563;05745 P001.0574;06713 P001.0557;06913 P001.0545;07249 P001.0568;07359 P001.0550;07784 P001.0560;07984 P001.0551;07785 P001.0565;07985 P001.0552;08110 P001.0561;08200 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00947 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (139893) 8388608, degreeTerms% "00947 1;00948 -1;04819 -1;04888 -1;05621 -1;05783 -1;05618 -1;05782 -1;06744 -1;06944 -1;07249 -1;07359 -1;07785 -1;07985 -1;07784 -1;07984 -1;08110 -1;08200 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00948 P001.0523;04819 P001.0579;04888 P001.0546;05618 P001.0558;05782 P001.0547;05621 P001.0564;05783 P001.0548;06744 P001.0559;06944 P001.0549;07249 P001.0568;07359 P001.0550;07784 P001.0560;07984 P001.0551;07785 P001.0565;07985 P001.0552;08110 P001.0561;08200 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2231639) 67108864, degreeTerms% "04023 1;04029 -1;15984 -1;16057 -1;16322 -1;16498 -1;16365 -1;16600 -1;17710 -1;17837 -1;16751 -1;16986 -1;18179 -1;18584 -1;18261 -1;18688 -1;19170 -1;19690 -1;16763 -1;16999 -1;18185 -1;18591 -1;18268 -1;18696 -1;19177 -1;19698 -1;19426 -1;19496 -1;20085 -1;20405 -1;20187 -1;20455 -1;20543 -1;20649 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04029 P002.0652;15984 P005.1612;16057 P005.1613;16322 P005.1614;16498 P005.1615;16365 P005.1616;16600 P005.1617;17710 P005.1618;17837 P005.1619;16751 P005.1620;16986 P005.1621;18179 P005.1622;18584 P005.1623;18261 P005.1624;18688 P005.1625;19170 P005.1626;19690 P005.1627;16763 P005.1628;16999 P005.1629;18185 P005.1630;18591 P005.1631;18268 P005.1632;18696 P005.1633;19177 P005.1634;19698 P005.1635;19426 P005.1636;19496 P005.1637;20085 P005.1638;20405 P005.1639;20187 P005.1640;20455 P005.1641;20543 P005.1642;20649 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02352
end
