module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-384519) 33554432, degreeTerms% "00989 1;00991 -1;04054 -1;04202 -1;04623 -1;04687 -1;05670 -2;05814 -2;06808 -2;07008 -2;07864 -1;08064 -1;08135 -1;08225 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00991 P001.0523;04054 P001.0562;04202 P001.0540;04623 P001.0555;04687 P001.0541;05670 P001.0563;05814 P001.0574;06808 P001.0557;07008 P001.0545;05670 P001.0564;05814 P001.0575;06808 P001.0559;07008 P001.0549;07864 P001.0565;08064 P001.0552;08135 P001.0561;08225 P001.0553"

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
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-147145) 67108864, degreeTerms% "00989 1;00992 -1;04053 -1;04201 -1;04623 -1;04687 -1;05667 -2;05811 -2;06808 -2;07008 -2;07863 -1;08063 -1;08135 -1;08225 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00992 P001.0523;04053 P001.0554;04201 P001.0539;04623 P001.0555;04687 P001.0541;05667 P001.0556;05811 P001.0543;06808 P001.0557;07008 P001.0545;05667 P001.0558;05811 P001.0547;06808 P001.0559;07008 P001.0549;07863 P001.0560;08063 P001.0551;08135 P001.0561;08225 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-295017) 67108864, degreeTerms% "00989 1;00990 -1;04849 -1;04897 -1;05670 -1;05814 -1;05667 -1;05811 -1;06808 -1;07008 -1;07294 -1;07404 -1;07864 -1;08064 -1;07863 -1;08063 -1;08135 -1;08225 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00990 P001.0566;04849 P001.0567;04897 P001.0542;05667 P001.0556;05811 P001.0543;05670 P001.0563;05814 P001.0574;06808 P001.0557;07008 P001.0545;07294 P001.0568;07404 P001.0550;07863 P001.0560;08063 P001.0551;07864 P001.0565;08064 P001.0552;08135 P001.0561;08225 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-295017) 67108864, degreeTerms% "00989 1;00990 -1;04849 -1;04897 -1;05670 -1;05814 -1;05667 -1;05811 -1;06808 -1;07008 -1;07294 -1;07404 -1;07864 -1;08064 -1;07863 -1;08063 -1;08135 -1;08225 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-906425) 67108864, degreeTerms% "04050 1;04055 -1;15988 -1;16061 -1;16327 -1;16503 -1;16373 -1;16613 -1;17714 -1;17845 -1;16767 -2;17008 -2;18190 -2;18602 -2;18275 -2;18707 -2;19195 -2;19723 -2;19411 -1;19481 -1;20100 -1;20411 -1;20204 -1;20461 -1;20547 -1;20653 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04055 P002.0652;15988 P005.1612;16061 P005.1613;16327 P005.1614;16503 P005.1615;16373 P005.1616;16613 P005.1617;17714 P005.1618;17845 P005.1619;16767 P005.1620;17008 P005.1621;18190 P005.1622;18602 P005.1623;18275 P005.1624;18707 P005.1625;19195 P005.1626;19723 P005.1627;16767 P005.1628;17008 P005.1629;18190 P005.1630;18602 P005.1631;18275 P005.1632;18707 P005.1633;19195 P005.1634;19723 P005.1635;19411 P005.1636;19481 P005.1637;20100 P005.1638;20411 P005.1639;20204 P005.1640;20461 P005.1689;20547 P005.1642;20653 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1621003) 67108864, degreeTerms% "04050 1;04054 -1;16025 -1;16061 -1;16456 -1;16503 -1;16547 -1;16613 -1;17813 -1;17845 -1;16924 -2;17008 -2;18502 -2;18602 -2;18672 -2;18707 -2;19657 -2;19723 -2;18999 -1;19481 -1;20382 -1;20411 -1;20434 -1;20461 -1;20595 -1;20653 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04054 P002.0652;16025 P005.1676;16061 P005.1613;16456 P005.1645;16503 P005.1615;16547 P005.1646;16613 P005.1617;17813 P005.1647;17845 P005.1619;16924 P005.1677;17008 P005.1621;18502 P005.1649;18602 P005.1623;18672 P005.1650;18707 P005.1625;19657 P005.1651;19723 P005.1627;16924 P005.1678;17008 P005.1629;18502 P005.1653;18602 P005.1631;18672 P005.1654;18707 P005.1633;19657 P005.1655;19723 P005.1635;18999 P005.1656;19481 P005.1637;20382 P005.1657;20411 P005.1639;20434 P005.1690;20461 P005.1689;20595 P005.1659;20653 P005.1643"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (62713) 33554432, degreeTerms% "04050 1;04053 -1;16240 -1;16327 -1;16456 -1;16503 -1;17691 -1;17714 -1;17813 -1;17845 -1;18109 -2;18190 -2;18502 -2;18602 -2;19140 -2;19195 -2;19657 -2;19723 -2;20061 -1;20100 -1;20382 -1;20411 -1;20499 -1;20547 -1;20595 -1;20653 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04053 P002.0652;16240 P005.1660;16327 P005.1614;16456 P005.1645;16503 P005.1615;17691 P005.1661;17714 P005.1618;17813 P005.1647;17845 P005.1619;18109 P005.1662;18190 P005.1622;18502 P005.1649;18602 P005.1623;19140 P005.1663;19195 P005.1626;19657 P005.1651;19723 P005.1627;18109 P005.1664;18190 P005.1630;18502 P005.1653;18602 P005.1631;19140 P005.1665;19195 P005.1634;19657 P005.1655;19723 P005.1635;20061 P005.1666;20100 P005.1638;20382 P005.1657;20411 P005.1639;20499 P005.1667;20547 P005.1642;20595 P005.1659;20653 P005.1643"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-66489) 33554432, degreeTerms% "04050 1;04052 -1;16303 -1;16373 -1;16547 -1;16613 -1;17691 -1;17714 -1;17813 -1;17845 -1;18246 -2;18275 -2;18672 -2;18707 -2;19140 -2;19195 -2;19657 -2;19723 -2;20165 -1;20204 -1;20434 -1;20461 -1;20499 -1;20547 -1;20595 -1;20653 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04052 P002.0652;16303 P005.1668;16373 P005.1616;16547 P005.1646;16613 P005.1617;17691 P005.1661;17714 P005.1618;17813 P005.1647;17845 P005.1619;18246 P005.1669;18275 P005.1624;18672 P005.1650;18707 P005.1625;19140 P005.1663;19195 P005.1626;19657 P005.1651;19723 P005.1627;18246 P005.1670;18275 P005.1632;18672 P005.1654;18707 P005.1633;19140 P005.1665;19195 P005.1634;19657 P005.1655;19723 P005.1635;20165 P005.1671;20204 P005.1640;20434 P005.1690;20461 P005.1689;20499 P005.1667;20547 P005.1642;20595 P005.1659;20653 P005.1643"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8405) 33554432, degreeTerms% "04050 1;04051 -1;16716 -1;16767 -1;16924 -1;17008 -1;18109 -1;18190 -1;18502 -1;18602 -1;18246 -1;18275 -1;18672 -1;18707 -1;19140 -1;19195 -1;19657 -1;19723 -1;18944 -1;19411 -1;18999 -1;19481 -1;20061 -1;20100 -1;20382 -1;20411 -1;20165 -1;20204 -1;20434 -1;20461 -1;20499 -1;20547 -1;20595 -1;20653 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04051 P005.1672;16716 P005.1673;16767 P005.1620;16924 P005.1677;17008 P005.1621;18109 P005.1662;18190 P005.1622;18502 P005.1649;18602 P005.1623;18246 P005.1669;18275 P005.1624;18672 P005.1650;18707 P005.1625;19140 P005.1663;19195 P005.1626;19657 P005.1651;19723 P005.1627;18944 P005.1674;19411 P005.1636;18999 P005.1656;19481 P005.1637;20061 P005.1666;20100 P005.1638;20382 P005.1657;20411 P005.1639;20165 P005.1671;20204 P005.1640;20434 P005.1690;20461 P005.1689;20499 P005.1667;20547 P005.1642;20595 P005.1659;20653 P005.1643"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-8405) 33554432, degreeTerms% "04050 1;04051 -1;16716 -1;16767 -1;16924 -1;17008 -1;18109 -1;18190 -1;18502 -1;18602 -1;18246 -1;18275 -1;18672 -1;18707 -1;19140 -1;19195 -1;19657 -1;19723 -1;18944 -1;19411 -1;18999 -1;19481 -1;20061 -1;20100 -1;20382 -1;20411 -1;20165 -1;20204 -1;20434 -1;20461 -1;20499 -1;20547 -1;20595 -1;20653 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4960501) 67108864, degreeTerms% "00335 1;00337 -1;01197 -1;01571 -1;02074 -1;02313 -1;02655 -1;02952 -1;03131 -1;03377 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00337 P001.0481;01197 P001.0535;01571 P001.0525;02074 P001.0532;02313 P002.0685;02655 P001.0536;02952 P001.0529;03131 P001.0534;03377 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-222411) 33554432, degreeTerms% "00335 1;00353 -1;00913 -1;01571 -1;01488 -1;02313 -1;02438 -1;02952 -1;02821 -1;03377 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00353 P001.0481;00913 P001.0523;01488 P002.0684;01571 P001.0525;02313 P002.0685;02438 P001.0527;02821 P001.0528;02952 P001.0529;03377 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (90967) 67108864, degreeTerms% "00335 1;00343 -1;01150 -1;02074 -1;01488 -1;02313 -1;02567 -1;03131 -1;02821 -1;03377 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00343 P001.0481;01150 P001.0572;01488 P002.0684;02074 P001.0532;02313 P002.0685;02567 P001.0573;02821 P001.0528;03131 P001.0534;03377 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-292849) 67108864, degreeTerms% "00335 1;00336 -1;01869 -1;02655 -1;02438 -1;02952 -1;02567 -1;03131 -1;02821 -1;03377 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00336 P001.0481;01869 P001.0537;02438 P001.0527;02567 P001.0573;02821 P001.0528;02655 P001.0536;02952 P001.0529;03131 P001.0534;03377 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-499111) 67108864, degreeTerms% "01193 1;01197 -1;04061 -1;04290 -1;05380 -1;05923 -1;05657 -1;06626 -1;08451 -1;09061 -1;06116 -1;06520 -1;08724 -1;08980 -1;09719 -1;10257 -1;10717 -1;10902 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01197 P002.0680;04061 P002.0681;04290 P002.0653;05380 P002.0669;05923 P002.0655;06116 P002.0677;06520 P002.0657;08724 P002.0671;08980 P005.1687;05657 P002.0682;06626 P002.0661;08451 P002.0673;09061 P002.0663;09719 P002.0679;10257 P002.0687;10717 P002.0675;10902 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1562913) 67108864, degreeTerms% "01193 1;01202 -1;04009 -1;04290 -1;05281 -1;05923 -1;06181 -1;06626 -1;08851 -1;09061 -1;05593 -1;06520 -1;08402 -1;08980 -1;09676 -1;10257 -1;10667 -1;10902 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01202 P002.0680;04009 P002.0652;04290 P002.0653;05281 P002.0654;05923 P002.0655;05593 P002.0656;06520 P002.0657;08402 P005.1688;08980 P005.1687;06181 P002.0660;06626 P002.0661;08851 P002.0662;09061 P002.0663;09676 P002.0686;10257 P002.0687;10667 P002.0666;10902 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-162783) 33554432, degreeTerms% "01193 1;01196 -1;04918 -1;05380 -1;05281 -1;05923 -1;08307 -1;08451 -1;08851 -1;09061 -1;08242 -1;08724 -1;08402 -1;08980 -1;10384 -1;10717 -1;10667 -1;10902 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01196 P002.0680;04918 P002.0688;05281 P002.0654;05380 P002.0669;05923 P002.0655;08242 P002.0689;08402 P005.1688;08724 P002.0671;08980 P005.1687;08307 P002.0672;08851 P002.0662;08451 P002.0673;09061 P002.0663;10384 P002.0674;10667 P002.0666;10717 P002.0675;10902 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1111037) 67108864, degreeTerms% "01193 1;01194 -1;05191 -1;05657 -1;06181 -1;06626 -1;08307 -1;08451 -1;08851 -1;09061 -1;09546 -1;09719 -1;09676 -1;10257 -1;10384 -1;10717 -1;10667 -1;10902 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01194 P002.0680;05191 P002.0683;06181 P002.0660;05657 P002.0682;06626 P002.0661;08307 P002.0672;08851 P002.0662;08451 P002.0673;09061 P002.0663;09546 P002.0678;09676 P002.0686;09719 P002.0679;10257 P002.0687;10384 P002.0674;10667 P002.0666;10717 P002.0675;10902 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2455757) 67108864, degreeTerms% "01193 1;01195 -1;05119 -1;06116 -1;05593 -1;06520 -1;08242 -1;08724 -1;08402 -1;08980 -1;09546 -1;09719 -1;09676 -1;10257 -1;10384 -1;10717 -1;10667 -1;10902 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01195 P002.0680;05119 P002.0676;05593 P002.0656;06116 P002.0677;06520 P002.0657;08242 P002.0689;08402 P005.1688;08724 P002.0671;08980 P005.1687;09546 P002.0678;09676 P002.0686;09719 P002.0679;10257 P002.0687;10384 P002.0674;10667 P002.0666;10717 P002.0675;10902 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-14889) 1048576, degreeTerms% "04056 1;04061 -1;15989 -1;16063 -1;16328 -1;16505 -1;16371 -1;16611 -1;17715 -1;17846 -1;16768 -2;17009 -2;18191 -2;18603 -2;18272 -2;18704 -2;19196 -2;19724 -2;19412 -1;19482 -1;20101 -1;20412 -1;20203 -1;20462 -1;20548 -1;20654 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04061 P002.0652;15989 P005.1612;16063 P005.1613;16328 P005.1614;16505 P005.1615;16371 P005.1616;16611 P005.1617;17715 P005.1618;17846 P005.1619;16768 P005.1620;17009 P005.1621;18191 P005.1622;18603 P005.1623;18272 P005.1624;18704 P005.1625;19196 P005.1626;19724 P005.1627;16768 P005.1628;17009 P005.1629;18191 P005.1630;18603 P005.1631;18272 P005.1632;18704 P005.1633;19196 P005.1634;19724 P005.1635;19412 P005.1636;19482 P005.1637;20101 P005.1638;20412 P005.1639;20203 P005.1640;20462 P005.1641;20548 P005.1642;20654 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-427409) 67108864, degreeTerms% "04056 1;04060 -1;16026 -1;16063 -1;16458 -1;16505 -1;16545 -1;16611 -1;17814 -1;17846 -1;16925 -2;17009 -2;18503 -2;18603 -2;18669 -2;18704 -2;19658 -2;19724 -2;19000 -1;19482 -1;20383 -1;20412 -1;20435 -1;20462 -1;20596 -1;20654 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04060 P002.0652;16026 P005.1676;16063 P005.1613;16458 P005.1645;16505 P005.1615;16545 P005.1646;16611 P005.1617;17814 P005.1647;17846 P005.1619;16925 P005.1677;17009 P005.1621;18503 P005.1649;18603 P005.1623;18669 P005.1650;18704 P005.1625;19658 P005.1651;19724 P005.1627;16925 P005.1678;17009 P005.1629;18503 P005.1653;18603 P005.1631;18669 P005.1654;18704 P005.1633;19658 P005.1655;19724 P005.1635;19000 P005.1656;19482 P005.1637;20383 P005.1657;20412 P005.1639;20435 P005.1658;20462 P005.1641;20596 P005.1659;20654 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (165415) 16777216, degreeTerms% "04056 1;04059 -1;16241 -1;16328 -1;16458 -1;16505 -1;17692 -1;17715 -1;17814 -1;17846 -1;18110 -2;18191 -2;18503 -2;18603 -2;19141 -2;19196 -2;19658 -2;19724 -2;20062 -1;20101 -1;20383 -1;20412 -1;20500 -1;20548 -1;20596 -1;20654 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04059 P002.0652;16241 P005.1660;16328 P005.1614;16458 P005.1645;16505 P005.1615;17692 P005.1661;17715 P005.1618;17814 P005.1647;17846 P005.1619;18110 P005.1662;18191 P005.1622;18503 P005.1649;18603 P005.1623;19141 P005.1663;19196 P005.1626;19658 P005.1651;19724 P005.1627;18110 P005.1664;18191 P005.1630;18503 P005.1653;18603 P005.1631;19141 P005.1665;19196 P005.1634;19658 P005.1655;19724 P005.1635;20062 P005.1666;20101 P005.1638;20383 P005.1657;20412 P005.1639;20500 P005.1667;20548 P005.1642;20596 P005.1659;20654 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (702589) 67108864, degreeTerms% "04056 1;04058 -1;16300 -1;16371 -1;16545 -1;16611 -1;17692 -1;17715 -1;17814 -1;17846 -1;18243 -2;18272 -2;18669 -2;18704 -2;19141 -2;19196 -2;19658 -2;19724 -2;20164 -1;20203 -1;20435 -1;20462 -1;20500 -1;20548 -1;20596 -1;20654 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04058 P002.0652;16300 P005.1668;16371 P005.1616;16545 P005.1646;16611 P005.1617;17692 P005.1661;17715 P005.1618;17814 P005.1647;17846 P005.1619;18243 P005.1669;18272 P005.1624;18669 P005.1650;18704 P005.1625;19141 P005.1663;19196 P005.1626;19658 P005.1651;19724 P005.1627;18243 P005.1670;18272 P005.1632;18669 P005.1654;18704 P005.1633;19141 P005.1665;19196 P005.1634;19658 P005.1655;19724 P005.1635;20164 P005.1671;20203 P005.1640;20435 P005.1658;20462 P005.1641;20500 P005.1667;20548 P005.1642;20596 P005.1659;20654 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-330509) 16777216, degreeTerms% "04056 1;04057 -1;16717 -1;16768 -1;16925 -1;17009 -1;18110 -1;18191 -1;18503 -1;18603 -1;18243 -1;18272 -1;18669 -1;18704 -1;19141 -1;19196 -1;19658 -1;19724 -1;18945 -1;19412 -1;19000 -1;19482 -1;20062 -1;20101 -1;20383 -1;20412 -1;20164 -1;20203 -1;20435 -1;20462 -1;20500 -1;20548 -1;20596 -1;20654 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04057 P005.1672;16717 P005.1673;16768 P005.1620;16925 P005.1677;17009 P005.1621;18110 P005.1662;18191 P005.1622;18503 P005.1649;18603 P005.1623;18243 P005.1669;18272 P005.1624;18669 P005.1650;18704 P005.1625;19141 P005.1663;19196 P005.1626;19658 P005.1651;19724 P005.1627;18945 P005.1674;19412 P005.1636;19000 P005.1656;19482 P005.1637;20062 P005.1666;20101 P005.1638;20383 P005.1657;20412 P005.1639;20164 P005.1671;20203 P005.1640;20435 P005.1658;20462 P005.1641;20500 P005.1667;20548 P005.1642;20596 P005.1659;20654 P005.1643"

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-330509) 16777216, degreeTerms% "04056 1;04057 -1;16717 -1;16768 -1;16925 -1;17009 -1;18110 -1;18191 -1;18503 -1;18603 -1;18243 -1;18272 -1;18669 -1;18704 -1;19141 -1;19196 -1;19658 -1;19724 -1;18945 -1;19412 -1;19000 -1;19482 -1;20062 -1;20101 -1;20383 -1;20412 -1;20164 -1;20203 -1;20435 -1;20462 -1;20500 -1;20548 -1;20596 -1;20654 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-203251) 33554432, degreeTerms% "00405 1;00407 -1;01252 -1;01630 -1;02158 -1;02366 -1;02634 -1;02938 -1;03223 -1;03469 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00407 P001.0481;01252 P001.0535;01630 P001.0525;02158 P001.0532;02366 P002.0685;02634 P001.0536;02938 P001.0570;03223 P001.0534;03469 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-287143) 67108864, degreeTerms% "00405 1;00416 -1;00950 -1;01630 -1;01625 -1;02366 -1;02425 -1;02938 -1;02926 -1;03469 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00416 P001.0481;00950 P001.0523;01625 P002.0684;01630 P001.0525;02366 P002.0685;02425 P001.0577;02926 P001.0528;02938 P001.0570;03469 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-837685) 67108864, degreeTerms% "00405 1;00410 -1;01247 -1;02158 -1;01625 -1;02366 -1;02622 -1;03223 -1;02926 -1;03469 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00410 P001.0481;01247 P001.0572;01625 P002.0684;02158 P001.0532;02366 P002.0685;02622 P001.0573;02926 P001.0528;03223 P001.0534;03469 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-281589) 33554432, degreeTerms% "00405 1;00406 -1;01837 -1;02634 -1;02425 -1;02938 -1;02622 -1;03223 -1;02926 -1;03469 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00406 P001.0481;01837 P001.0537;02425 P001.0577;02622 P001.0573;02926 P001.0528;02634 P001.0536;02938 P001.0570;03223 P001.0534;03469 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1972345) 67108864, degreeTerms% "01248 1;01252 -1;04067 -1;04312 -1;05394 -1;05952 -1;05650 -1;06619 -1;08471 -1;09081 -1;06141 -1;06555 -1;08766 -1;09006 -1;09712 -1;10252 -1;10724 -1;10921 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01252 P002.0680;04067 P002.0681;04312 P002.0653;05394 P002.0669;05952 P002.0655;06141 P002.0677;06555 P002.0657;08766 P002.0671;09006 P005.1687;05650 P002.0682;06619 P002.0661;08471 P002.0673;09081 P002.0663;09712 P002.0679;10252 P002.0665;10724 P002.0675;10921 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2616621) 67108864, degreeTerms% "01248 1;01257 -1;04028 -1;04312 -1;05344 -1;05952 -1;06168 -1;06619 -1;08872 -1;09081 -1;05621 -1;06555 -1;08422 -1;09006 -1;09671 -1;10252 -1;10688 -1;10921 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01257 P002.0680;04028 P002.0652;04312 P002.0653;05344 P002.0654;05952 P002.0655;05621 P002.0656;06555 P002.0657;08422 P005.1688;09006 P005.1687;06168 P002.0660;06619 P002.0661;08872 P002.0662;09081 P002.0663;09671 P002.0664;10252 P002.0665;10688 P002.0666;10921 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (477635) 16777216, degreeTerms% "01248 1;01251 -1;04929 -1;05394 -1;05344 -1;05952 -1;08319 -1;08471 -1;08872 -1;09081 -1;08277 -1;08766 -1;08422 -1;09006 -1;10403 -1;10724 -1;10688 -1;10921 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01251 P002.0680;04929 P002.0688;05344 P002.0654;05394 P002.0669;05952 P002.0655;08277 P002.0689;08422 P005.1688;08766 P002.0671;09006 P005.1687;08319 P002.0672;08872 P002.0662;08471 P002.0673;09081 P002.0663;10403 P002.0674;10688 P002.0666;10724 P002.0675;10921 P002.0667"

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

end EN.Certificate.ReplayDegreeRows.Rows02448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1426385) 67108864, degreeTerms% "01248 1;01249 -1;05177 -1;05650 -1;06168 -1;06619 -1;08319 -1;08471 -1;08872 -1;09081 -1;09539 -1;09712 -1;09671 -1;10252 -1;10403 -1;10724 -1;10688 -1;10921 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01249 P002.0680;05177 P002.0683;06168 P002.0660;05650 P002.0682;06619 P002.0661;08319 P002.0672;08872 P002.0662;08471 P002.0673;09081 P002.0663;09539 P002.0678;09671 P002.0664;09712 P002.0679;10252 P002.0665;10403 P002.0674;10688 P002.0666;10724 P002.0675;10921 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2072153) 33554432, degreeTerms% "01248 1;01250 -1;05147 -1;06141 -1;05621 -1;06555 -1;08277 -1;08766 -1;08422 -1;09006 -1;09539 -1;09712 -1;09671 -1;10252 -1;10403 -1;10724 -1;10688 -1;10921 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01250 P002.0680;05147 P002.0676;05621 P002.0656;06141 P002.0677;06555 P002.0657;08277 P002.0689;08422 P005.1688;08766 P002.0671;09006 P005.1687;09539 P002.0678;09671 P002.0664;09712 P002.0679;10252 P002.0665;10403 P002.0674;10688 P002.0666;10724 P002.0675;10921 P002.0667"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2483971) 67108864, degreeTerms% "04062 1;04067 -1;15990 -1;16064 -1;16330 -1;16507 -1;16370 -1;16610 -1;17718 -1;17849 -1;16770 -2;17011 -2;18194 -2;18606 -2;18271 -2;18703 -2;19197 -2;19725 -2;19417 -1;19487 -1;20102 -1;20413 -1;20202 -1;20461 -1;20549 -1;20655 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04067 P002.0652;15990 P005.1612;16064 P005.1613;16330 P005.1614;16507 P005.1615;16370 P005.1616;16610 P005.1617;17718 P005.1618;17849 P005.1619;16770 P005.1620;17011 P005.1621;18194 P005.1622;18606 P005.1623;18271 P005.1624;18703 P005.1625;19197 P005.1626;19725 P005.1627;16770 P005.1628;17011 P005.1629;18194 P005.1630;18606 P005.1631;18271 P005.1632;18703 P005.1633;19197 P005.1634;19725 P005.1635;19417 P005.1636;19487 P005.1637;20102 P005.1638;20413 P005.1639;20202 P005.1640;20461 P005.1641;20549 P005.1642;20655 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1210327) 33554432, degreeTerms% "04062 1;04066 -1;16029 -1;16064 -1;16463 -1;16507 -1;16543 -1;16610 -1;17817 -1;17849 -1;16929 -2;17011 -2;18506 -2;18606 -2;18668 -2;18703 -2;19659 -2;19725 -2;19004 -1;19487 -1;20384 -1;20413 -1;20434 -1;20461 -1;20597 -1;20655 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04066 P002.0652;16029 P005.1676;16064 P005.1613;16463 P005.1645;16507 P005.1615;16543 P005.1646;16610 P005.1617;17817 P005.1647;17849 P005.1619;16929 P005.1677;17011 P005.1621;18506 P005.1649;18606 P005.1623;18668 P005.1650;18703 P005.1625;19659 P005.1651;19725 P005.1627;16929 P005.1678;17011 P005.1629;18506 P005.1653;18606 P005.1631;18668 P005.1654;18703 P005.1633;19659 P005.1655;19725 P005.1635;19004 P005.1656;19487 P005.1637;20384 P005.1657;20413 P005.1639;20434 P005.1658;20461 P005.1641;20597 P005.1659;20655 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1198101) 67108864, degreeTerms% "04062 1;04065 -1;16242 -1;16330 -1;16463 -1;16507 -1;17694 -1;17718 -1;17817 -1;17849 -1;18113 -2;18194 -2;18506 -2;18606 -2;19142 -2;19197 -2;19659 -2;19725 -2;20063 -1;20102 -1;20384 -1;20413 -1;20501 -1;20549 -1;20597 -1;20655 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04065 P002.0652;16242 P005.1660;16330 P005.1614;16463 P005.1645;16507 P005.1615;17694 P005.1661;17718 P005.1618;17817 P005.1647;17849 P005.1619;18113 P005.1662;18194 P005.1622;18506 P005.1649;18606 P005.1623;19142 P005.1663;19197 P005.1626;19659 P005.1651;19725 P005.1627;18113 P005.1664;18194 P005.1630;18506 P005.1653;18606 P005.1631;19142 P005.1665;19197 P005.1634;19659 P005.1655;19725 P005.1635;20063 P005.1666;20102 P005.1638;20384 P005.1657;20413 P005.1639;20501 P005.1667;20549 P005.1642;20597 P005.1659;20655 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (107447) 4194304, degreeTerms% "04062 1;04064 -1;16298 -1;16370 -1;16543 -1;16610 -1;17694 -1;17718 -1;17817 -1;17849 -1;18242 -2;18271 -2;18668 -2;18703 -2;19142 -2;19197 -2;19659 -2;19725 -2;20163 -1;20202 -1;20434 -1;20461 -1;20501 -1;20549 -1;20597 -1;20655 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04064 P002.0652;16298 P005.1668;16370 P005.1616;16543 P005.1646;16610 P005.1617;17694 P005.1661;17718 P005.1618;17817 P005.1647;17849 P005.1619;18242 P005.1669;18271 P005.1624;18668 P005.1650;18703 P005.1625;19142 P005.1663;19197 P005.1626;19659 P005.1651;19725 P005.1627;18242 P005.1670;18271 P005.1632;18668 P005.1654;18703 P005.1633;19142 P005.1665;19197 P005.1634;19659 P005.1655;19725 P005.1635;20163 P005.1671;20202 P005.1640;20434 P005.1658;20461 P005.1641;20501 P005.1667;20549 P005.1642;20597 P005.1659;20655 P005.1643"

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
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2458987) 67108864, degreeTerms% "04062 1;04063 -1;16719 -1;16770 -1;16929 -1;17011 -1;18113 -1;18194 -1;18506 -1;18606 -1;18242 -1;18271 -1;18668 -1;18703 -1;19142 -1;19197 -1;19659 -1;19725 -1;18949 -1;19417 -1;19004 -1;19487 -1;20063 -1;20102 -1;20384 -1;20413 -1;20163 -1;20202 -1;20434 -1;20461 -1;20501 -1;20549 -1;20597 -1;20655 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04063 P005.1672;16719 P005.1673;16770 P005.1620;16929 P005.1677;17011 P005.1621;18113 P005.1662;18194 P005.1622;18506 P005.1649;18606 P005.1623;18242 P005.1669;18271 P005.1624;18668 P005.1650;18703 P005.1625;19142 P005.1663;19197 P005.1626;19659 P005.1651;19725 P005.1627;18949 P005.1674;19417 P005.1636;19004 P005.1656;19487 P005.1637;20063 P005.1666;20102 P005.1638;20384 P005.1657;20413 P005.1639;20163 P005.1671;20202 P005.1640;20434 P005.1658;20461 P005.1641;20501 P005.1667;20549 P005.1642;20597 P005.1659;20655 P005.1643"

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

noncomputable def row7 : WeightedRow := ⟨mkRat (2458987) 67108864, degreeTerms% "04062 1;04063 -1;16719 -1;16770 -1;16929 -1;17011 -1;18113 -1;18194 -1;18506 -1;18606 -1;18242 -1;18271 -1;18668 -1;18703 -1;19142 -1;19197 -1;19659 -1;19725 -1;18949 -1;19417 -1;19004 -1;19487 -1;20063 -1;20102 -1;20384 -1;20413 -1;20163 -1;20202 -1;20434 -1;20461 -1;20501 -1;20549 -1;20597 -1;20655 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (198373) 8388608, degreeTerms% "00477 1;00479 -1;01292 -1;01709 -1;02563 -1;03109 -1;02640 -1;03233 -1;03098 -1;03608 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00479 P002.0695;01292 P002.0696;02563 P002.0697;02640 P002.0698;03098 P002.0699;01709 P002.0700;03109 P002.0701;03233 P002.0702;03608 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (104817) 33554432, degreeTerms% "00477 1;00478 -1;01423 -1;01709 -1;02625 -1;03109 -1;02777 -1;03233 -1;03220 -1;03608 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00478 P002.0695;01423 P002.0704;02625 P002.0705;02777 P002.0706;03220 P002.0707;01709 P002.0700;03109 P002.0701;03233 P002.0702;03608 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1486743) 33554432, degreeTerms% "00477 1;00488 -1;01281 -1;02563 -1;02625 -1;03109 -1;01700 -1;03098 -1;03220 -1;03608 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00488 P002.0695;01281 P002.0708;01700 P002.0709;02563 P002.0697;03098 P002.0699;02625 P002.0705;03220 P002.0707;03109 P002.0701;03608 P002.0703"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8489167) 67108864, degreeTerms% "00477 1;00484 -1;01418 -1;02640 -1;02777 -1;03233 -1;01700 -1;03098 -1;03220 -1;03608 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00484 P002.0695;01418 P002.0710;01700 P002.0709;02640 P002.0698;03098 P002.0699;02777 P002.0706;03220 P002.0707;03233 P002.0702;03608 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1280051) 67108864, degreeTerms% "01287 1;01292 -1;04073 -1;04323 -1;05496 -1;06661 -1;05545 -1;06715 -1;08343 -1;09223 -1;07251 -1;07787 -1;09861 -1;10480 -1;09910 -1;10536 -1;11001 -1;11426 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01292 P002.0708;04073 P002.0711;04323 P002.0712;05496 P002.0713;06661 P002.0714;05545 P002.0715;06715 P002.0716;08343 P002.0717;09223 P002.0718;07251 P002.0719;07787 P002.0720;09861 P002.0721;10480 P002.0722;09910 P002.0723;10536 P002.0724;11001 P002.0725;11426 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2739853) 33554432, degreeTerms% "01287 1;01291 -1;04215 -1;04323 -1;06213 -1;06661 -1;06262 -1;06715 -1;09093 -1;09223 -1;07600 -1;07787 -1;10280 -1;10480 -1;10313 -1;10536 -1;11201 -1;11426 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01291 P002.0708;04215 P002.0727;04323 P002.0712;06213 P002.0728;06661 P002.0714;06262 P002.0729;06715 P002.0716;09093 P002.0730;09223 P002.0718;07600 P002.0731;07787 P002.0720;10280 P002.0732;10480 P002.0722;10313 P002.0733;10536 P002.0724;11201 P002.0734;11426 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1837339) 67108864, degreeTerms% "01287 1;01290 -1;04993 -1;05496 -1;06213 -1;06661 -1;07410 -1;08343 -1;09093 -1;09223 -1;09746 -1;09861 -1;10280 -1;10480 -1;10932 -1;11001 -1;11201 -1;11426 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01290 P002.0708;04993 P002.0751;05496 P002.0713;06213 P002.0728;06661 P002.0714;07410 P002.0736;08343 P002.0717;09093 P002.0730;09223 P002.0718;09746 P002.0737;09861 P002.0721;10280 P002.0732;10480 P002.0722;10932 P002.0738;11001 P002.0725;11201 P002.0734;11426 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1532215) 33554432, degreeTerms% "01287 1;01289 -1;05018 -1;05545 -1;06262 -1;06715 -1;07410 -1;08343 -1;09093 -1;09223 -1;09764 -1;09910 -1;10313 -1;10536 -1;10932 -1;11001 -1;11201 -1;11426 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01289 P002.0708;05018 P002.0739;05545 P002.0715;06262 P002.0729;06715 P002.0716;07410 P002.0736;08343 P002.0717;09093 P002.0730;09223 P002.0718;09764 P002.0740;09910 P002.0723;10313 P002.0733;10536 P002.0724;10932 P002.0738;11001 P002.0725;11201 P002.0734;11426 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1120619) 16777216, degreeTerms% "01287 1;01288 -1;07043 -1;07251 -1;07600 -1;07787 -1;09746 -1;09861 -1;10280 -1;10480 -1;09764 -1;09910 -1;10313 -1;10536 -1;10932 -1;11001 -1;11201 -1;11426 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01288 P002.0708;07043 P002.0741;07251 P002.0719;07600 P002.0731;07787 P002.0720;09746 P002.0737;09861 P002.0721;10280 P002.0732;10480 P002.0722;09764 P002.0740;09910 P002.0723;10313 P002.0733;10536 P002.0724;10932 P002.0738;11001 P002.0725;11201 P002.0734;11426 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1723083) 67108864, degreeTerms% "04068 1;04073 -1;15991 -1;16065 -1;16347 -1;16616 -1;16354 -1;16624 -1;17698 -1;17873 -1;16821 -2;17179 -2;18307 -2;18746 -2;18315 -2;18755 -2;19232 -2;19768 -2;19909 -1;19958 -1;20244 -1;20511 -1;20251 -1;20519 -1;20675 -1;20747 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04073 P002.0711;15991 P005.1691;16065 P005.1692;16347 P005.1693;16616 P005.1694;16354 P005.1695;16624 P005.1696;17698 P005.1697;17873 P005.1698;16821 P005.1699;17179 P005.1700;18307 P005.1701;18746 P005.1702;18315 P005.1703;18755 P005.1704;19232 P005.1705;19768 P005.1706;16821 P005.1707;17179 P005.1708;18307 P005.1709;18746 P005.1710;18315 P005.1711;18755 P005.1712;19232 P005.1713;19768 P005.1714;19909 P005.1715;19958 P005.1716;20244 P005.1717;20511 P005.1718;20251 P005.1719;20519 P005.1720;20675 P005.1721;20747 P005.1722"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1936033) 67108864, degreeTerms% "04068 1;04072 -1;16032 -1;16065 -1;16550 -1;16616 -1;16557 -1;16624 -1;17851 -1;17873 -1;17117 -2;17179 -2;18709 -2;18746 -2;18715 -2;18755 -2;19726 -2;19768 -2;19940 -1;19958 -1;20463 -1;20511 -1;20471 -1;20519 -1;20710 -1;20747 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04072 P002.0711;16032 P005.1723;16065 P005.1692;16550 P005.1724;16616 P005.1694;16557 P005.1725;16624 P005.1696;17851 P005.1726;17873 P005.1698;17117 P005.1727;17179 P005.1700;18709 P005.1728;18746 P005.1702;18715 P005.1729;18755 P005.1704;19726 P005.1730;19768 P005.1706;17117 P005.1731;17179 P005.1708;18709 P005.1732;18746 P005.1710;18715 P005.1733;18755 P005.1712;19726 P005.1734;19768 P005.1714;19940 P005.1735;19958 P005.1716;20463 P005.1736;20511 P005.1718;20471 P005.1737;20519 P005.1720;20710 P005.1738;20747 P005.1722"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2964403) 33554432, degreeTerms% "04068 1;04071 -1;16260 -1;16347 -1;16550 -1;16616 -1;17667 -1;17698 -1;17851 -1;17873 -1;18277 -2;18307 -2;18709 -2;18746 -2;19198 -2;19232 -2;19726 -2;19768 -2;20205 -1;20244 -1;20463 -1;20511 -1;20656 -1;20675 -1;20710 -1;20747 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04071 P002.0711;16260 P005.1739;16347 P005.1693;16550 P005.1724;16616 P005.1694;17667 P005.1740;17698 P005.1697;17851 P005.1726;17873 P005.1698;18277 P005.1741;18307 P005.1701;18709 P005.1728;18746 P005.1702;19198 P005.1742;19232 P005.1705;19726 P005.1730;19768 P005.1706;18277 P005.1743;18307 P005.1709;18709 P005.1732;18746 P005.1710;19198 P005.1744;19232 P005.1713;19726 P005.1734;19768 P005.1714;20205 P005.1745;20244 P005.1717;20463 P005.1736;20511 P005.1718;20656 P005.1746;20675 P005.1721;20710 P005.1738;20747 P005.1722"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-707345) 67108864, degreeTerms% "04068 1;04070 -1;16266 -1;16354 -1;16557 -1;16624 -1;17667 -1;17698 -1;17851 -1;17873 -1;18282 -2;18315 -2;18715 -2;18755 -2;19198 -2;19232 -2;19726 -2;19768 -2;20212 -1;20251 -1;20471 -1;20519 -1;20656 -1;20675 -1;20710 -1;20747 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04070 P002.0711;16266 P005.1747;16354 P005.1695;16557 P005.1725;16624 P005.1696;17667 P005.1740;17698 P005.1697;17851 P005.1726;17873 P005.1698;18282 P005.1748;18315 P005.1703;18715 P005.1729;18755 P005.1704;19198 P005.1742;19232 P005.1705;19726 P005.1730;19768 P005.1706;18282 P005.1749;18315 P005.1711;18715 P005.1733;18755 P005.1712;19198 P005.1744;19232 P005.1713;19726 P005.1734;19768 P005.1714;20212 P005.1750;20251 P005.1719;20471 P005.1737;20519 P005.1720;20656 P005.1746;20675 P005.1721;20710 P005.1738;20747 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-248727) 67108864, degreeTerms% "04068 1;04069 -1;16778 -1;16821 -1;17117 -1;17179 -1;18277 -1;18307 -1;18709 -1;18746 -1;18282 -1;18315 -1;18715 -1;18755 -1;19198 -1;19232 -1;19726 -1;19768 -1;19895 -1;19909 -1;19940 -1;19958 -1;20205 -1;20244 -1;20463 -1;20511 -1;20212 -1;20251 -1;20471 -1;20519 -1;20656 -1;20675 -1;20710 -1;20747 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04069 P005.1751;16778 P005.1752;16821 P005.1699;17117 P005.1727;17179 P005.1700;18277 P005.1741;18307 P005.1701;18709 P005.1728;18746 P005.1702;18282 P005.1748;18315 P005.1703;18715 P005.1729;18755 P005.1704;19198 P005.1742;19232 P005.1705;19726 P005.1730;19768 P005.1706;19895 P005.1753;19909 P005.1715;19940 P005.1735;19958 P005.1716;20205 P005.1745;20244 P005.1717;20463 P005.1736;20511 P005.1718;20212 P005.1750;20251 P005.1719;20471 P005.1737;20519 P005.1720;20656 P005.1746;20675 P005.1721;20710 P005.1738;20747 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-248727) 67108864, degreeTerms% "04068 1;04069 -1;16778 -1;16821 -1;17117 -1;17179 -1;18277 -1;18307 -1;18709 -1;18746 -1;18282 -1;18315 -1;18715 -1;18755 -1;19198 -1;19232 -1;19726 -1;19768 -1;19895 -1;19909 -1;19940 -1;19958 -1;20205 -1;20244 -1;20463 -1;20511 -1;20212 -1;20251 -1;20471 -1;20519 -1;20656 -1;20675 -1;20710 -1;20747 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1167239) 16777216, degreeTerms% "00509 1;00512 -1;01308 -1;01725 -1;02585 -2;03146 -2;03156 -1;03626 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00512 P002.0695;01308 P002.0708;01725 P002.0709;02585 P002.0697;03146 P002.0699;02585 P002.0705;03146 P002.0707;03156 P002.0701;03626 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3772365) 67108864, degreeTerms% "00509 1;00511 -1;01440 -1;01725 -1;02701 -2;03146 -2;03236 -1;03626 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00511 P002.0695;01440 P002.0710;01725 P002.0709;02701 P002.0698;03146 P002.0699;02701 P002.0742;03146 P002.0707;03236 P002.0702;03626 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2142487) 67108864, degreeTerms% "00509 1;00510 -1;01339 -1;02585 -1;02701 -1;03146 -1;01732 -1;03156 -1;03236 -1;03626 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00510 P002.0743;01339 P002.0696;02585 P002.0697;02701 P002.0698;03146 P002.0699;01732 P002.0700;03156 P002.0701;03236 P002.0702;03626 P002.0703"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2142487) 67108864, degreeTerms% "00509 1;00510 -1;01339 -1;02585 -1;02701 -1;03146 -1;01732 -1;03156 -1;03236 -1;03626 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-162609) 33554432, degreeTerms% "01304 1;01308 -1;04078 -1;04329 -1;05503 -2;06674 -2;08349 -1;09229 -1;07256 -1;07793 -1;09868 -2;10487 -2;11007 -1;11432 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01308 P002.0708;04078 P002.0711;04329 P002.0712;05503 P002.0713;06674 P002.0714;05503 P002.0715;06674 P002.0716;08349 P002.0717;09229 P002.0718;07256 P002.0719;07793 P002.0720;09868 P002.0721;10487 P002.0722;09868 P002.0723;10487 P002.0724;11007 P002.0725;11432 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-95051) 2097152, degreeTerms% "01304 1;01307 -1;04221 -1;04329 -1;06220 -2;06674 -2;09098 -1;09229 -1;07606 -1;07793 -1;10287 -2;10487 -2;11207 -1;11432 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01307 P002.0708;04221 P002.0727;04329 P002.0712;06220 P002.0728;06674 P002.0714;06220 P002.0729;06674 P002.0716;09098 P002.0730;09229 P002.0718;07606 P002.0731;07793 P002.0720;10287 P002.0744;10487 P002.0722;10287 P002.0733;10487 P002.0724;11207 P002.0734;11432 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (757289) 67108864, degreeTerms% "01304 1;01306 -1;05000 -1;05503 -1;06220 -1;06674 -1;07423 -1;08349 -1;09098 -1;09229 -1;09753 -1;09868 -1;10287 -1;10487 -1;10938 -1;11007 -1;11207 -1;11432 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01306 P002.0745;05000 P002.0735;05503 P002.0713;06220 P002.0728;06674 P002.0714;07423 P002.0736;08349 P002.0717;09098 P002.0730;09229 P002.0718;09753 P002.0746;09868 P002.0721;10287 P002.0744;10487 P002.0722;10938 P002.0747;11007 P002.0725;11207 P002.0734;11432 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (757289) 67108864, degreeTerms% "01304 1;01306 -1;05000 -1;05503 -1;06220 -1;06674 -1;07423 -1;08349 -1;09098 -1;09229 -1;09753 -1;09868 -1;10287 -1;10487 -1;10938 -1;11007 -1;11207 -1;11432 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4258139) 33554432, degreeTerms% "01304 1;01305 -1;07049 -1;07256 -1;07606 -1;07793 -1;09753 -2;09868 -2;10287 -2;10487 -2;10938 -1;11007 -1;11207 -1;11432 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01305 P002.0708;07049 P002.0741;07256 P002.0719;07606 P002.0731;07793 P002.0720;09753 P002.0746;09868 P002.0721;10287 P002.0744;10487 P002.0722;09753 P002.0740;09868 P002.0723;10287 P002.0733;10487 P002.0724;10938 P002.0747;11007 P002.0725;11207 P002.0734;11432 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02480
end
