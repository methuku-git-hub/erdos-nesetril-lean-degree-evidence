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
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P003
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-779499) 67108864, degreeTerms% "04023 1;04028 -1;16029 -1;16057 -1;16450 -1;16498 -1;16538 -1;16600 -1;17801 -1;17837 -1;16917 -1;16986 -1;18484 -1;18584 -1;18642 -1;18688 -1;19624 -1;19690 -1;16929 -1;16999 -1;18491 -1;18591 -1;18657 -1;18696 -1;19632 -1;19698 -1;19008 -1;19496 -1;20376 -1;20405 -1;20428 -1;20455 -1;20591 -1;20649 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04028 P002.0652;16029 P005.1644;16057 P005.1613;16450 P005.1645;16498 P005.1615;16538 P005.1646;16600 P005.1617;17801 P005.1647;17837 P005.1619;16917 P005.1648;16986 P005.1621;18484 P005.1649;18584 P005.1623;18642 P005.1650;18688 P005.1625;19624 P005.1651;19690 P005.1627;16929 P005.1652;16999 P005.1629;18491 P005.1653;18591 P005.1631;18657 P005.1654;18696 P005.1633;19632 P005.1655;19698 P005.1635;19008 P005.1656;19496 P005.1637;20376 P005.1657;20405 P005.1639;20428 P005.1658;20455 P005.1641;20591 P005.1659;20649 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-222877) 67108864, degreeTerms% "04023 1;04027 -1;16236 -1;16322 -1;16450 -1;16498 -1;17686 -1;17710 -1;17801 -1;17837 -1;18098 -1;18179 -1;18484 -1;18584 -1;19115 -1;19170 -1;19624 -1;19690 -1;18104 -1;18185 -1;18491 -1;18591 -1;19122 -1;19177 -1;19632 -1;19698 -1;20046 -1;20085 -1;20376 -1;20405 -1;20495 -1;20543 -1;20591 -1;20649 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04027 P002.0652;16236 P005.1660;16322 P005.1614;16450 P005.1645;16498 P005.1615;17686 P005.1661;17710 P005.1618;17801 P005.1647;17837 P005.1619;18098 P005.1662;18179 P005.1622;18484 P005.1649;18584 P005.1623;19115 P005.1663;19170 P005.1626;19624 P005.1651;19690 P005.1627;18104 P005.1664;18185 P005.1630;18491 P005.1653;18591 P005.1631;19122 P005.1665;19177 P005.1634;19632 P005.1655;19698 P005.1635;20046 P005.1666;20085 P005.1638;20376 P005.1657;20405 P005.1639;20495 P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (842727) 67108864, degreeTerms% "04023 1;04026 -1;16293 -1;16365 -1;16538 -1;16600 -1;17686 -1;17710 -1;17801 -1;17837 -1;18224 -1;18261 -1;18642 -1;18688 -1;19115 -1;19170 -1;19624 -1;19690 -1;18237 -1;18268 -1;18657 -1;18696 -1;19122 -1;19177 -1;19632 -1;19698 -1;20148 -1;20187 -1;20428 -1;20455 -1;20495 -1;20543 -1;20591 -1;20649 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04026 P002.0652;16293 P005.1668;16365 P005.1616;16538 P005.1646;16600 P005.1617;17686 P005.1661;17710 P005.1618;17801 P005.1647;17837 P005.1619;18224 P005.1669;18261 P005.1624;18642 P005.1650;18688 P005.1625;19115 P005.1663;19170 P005.1626;19624 P005.1651;19690 P005.1627;18237 P005.1670;18268 P005.1632;18657 P005.1654;18696 P005.1633;19122 P005.1665;19177 P005.1634;19632 P005.1655;19698 P005.1635;20148 P005.1671;20187 P005.1640;20428 P005.1658;20455 P005.1641;20495 P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-18051) 8388608, degreeTerms% "04023 1;04025 -1;16701 -1;16751 -1;16917 -1;16986 -1;18098 -1;18179 -1;18484 -1;18584 -1;18224 -1;18261 -1;18642 -1;18688 -1;19115 -1;19170 -1;19624 -1;19690 -1;18953 -1;19426 -1;19008 -1;19496 -1;20046 -1;20085 -1;20376 -1;20405 -1;20148 -1;20187 -1;20428 -1;20455 -1;20495 -1;20543 -1;20591 -1;20649 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04025 P002.0652;16701 P005.1673;16751 P005.1620;16917 P005.1648;16986 P005.1621;18098 P005.1662;18179 P005.1622;18484 P005.1649;18584 P005.1623;18224 P005.1669;18261 P005.1624;18642 P005.1650;18688 P005.1625;19115 P005.1663;19170 P005.1626;19624 P005.1651;19690 P005.1627;18953 P005.1674;19426 P005.1636;19008 P005.1656;19496 P005.1637;20046 P005.1666;20085 P005.1638;20376 P005.1657;20405 P005.1639;20148 P005.1671;20187 P005.1640;20428 P005.1658;20455 P005.1641;20495 P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04023 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (114373) 8388608, degreeTerms% "04023 1;04024 -1;16712 -1;16763 -1;16929 -1;16999 -1;18104 -1;18185 -1;18491 -1;18591 -1;18237 -1;18268 -1;18657 -1;18696 -1;19122 -1;19177 -1;19632 -1;19698 -1;18953 -1;19426 -1;19008 -1;19496 -1;20046 -1;20085 -1;20376 -1;20405 -1;20148 -1;20187 -1;20428 -1;20455 -1;20495 -1;20543 -1;20591 -1;20649 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04024 P002.0652;16712 P005.1675;16763 P005.1628;16929 P005.1652;16999 P005.1629;18104 P005.1664;18185 P005.1630;18491 P005.1653;18591 P005.1631;18237 P005.1670;18268 P005.1632;18657 P005.1654;18696 P005.1633;19122 P005.1665;19177 P005.1634;19632 P005.1655;19698 P005.1635;18953 P005.1674;19426 P005.1636;19008 P005.1656;19496 P005.1637;20046 P005.1666;20085 P005.1638;20376 P005.1657;20405 P005.1639;20148 P005.1671;20187 P005.1640;20428 P005.1658;20455 P005.1641;20495 P005.1667;20543 P005.1642;20591 P005.1659;20649 P005.1643"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_123_5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2353865) 67108864, degreeTerms% "00961 1;00967 -1;03862 -1;04189 -1;04188 -1;04676 -1;04871 -2;05757 -2;05754 -2;06919 -2;07364 -1;07991 -1;07990 -1;08205 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00967 P001.0523;03862 P001.0538;04188 P005.1679;04189 P001.0540;04676 P005.1680;04871 P001.0578;05754 P001.0543;05757 P001.0574;06919 P001.0545;04871 P001.0601;05754 P001.0547;05757 P001.0575;06919 P001.0549;07364 P001.0550;07990 P001.0551;07991 P001.0552;08205 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-655751) 16777216, degreeTerms% "00961 1;00963 -1;04034 -1;04189 -1;04605 -1;04676 -1;05558 -2;05757 -2;06719 -2;06919 -2;07791 -1;07991 -1;08115 -1;08205 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00963 P001.0523;04034 P001.0562;04189 P001.0540;04605 P001.0555;04676 P005.1680;05558 P001.0563;05757 P001.0574;06719 P001.0557;06919 P001.0545;05558 P001.0564;05757 P001.0575;06719 P001.0559;06919 P001.0549;07791 P001.0565;07991 P001.0552;08115 P001.0561;08205 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-122047) 8388608, degreeTerms% "00961 1;00964 -1;04033 -1;04188 -1;04605 -1;04676 -1;05555 -2;05754 -2;06719 -2;06919 -2;07790 -1;07990 -1;08115 -1;08205 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00964 P001.0523;04033 P001.0554;04188 P005.1679;04605 P001.0555;04676 P005.1680;05555 P001.0556;05754 P001.0543;06719 P001.0557;06919 P001.0545;05555 P001.0558;05754 P001.0547;06719 P001.0559;06919 P001.0549;07790 P001.0560;07990 P001.0551;08115 P001.0561;08205 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00961 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (606729) 67108864, degreeTerms% "00961 1;00962 -1;04767 -1;04871 -1;05558 -1;05757 -1;05555 -1;05754 -1;06719 -1;06919 -1;07254 -1;07364 -1;07791 -1;07991 -1;07790 -1;07990 -1;08115 -1;08205 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00962 P001.0566;04767 P001.0567;04871 P001.0578;05555 P001.0556;05754 P001.0543;05558 P001.0563;05757 P001.0574;06719 P001.0557;06919 P001.0545;07254 P001.0568;07364 P001.0550;07790 P001.0560;07990 P001.0551;07791 P001.0565;07991 P001.0552;08115 P001.0561;08205 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (606729) 67108864, degreeTerms% "00961 1;00962 -1;04767 -1;04871 -1;05558 -1;05757 -1;05555 -1;05754 -1;06719 -1;06919 -1;07254 -1;07364 -1;07791 -1;07991 -1;07790 -1;07990 -1;08115 -1;08205 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2973853) 67108864, degreeTerms% "04030 1;04035 -1;15985 -1;16058 -1;16323 -1;16499 -1;16366 -1;16601 -1;17711 -1;17838 -1;16754 -2;16988 -2;18180 -2;18585 -2;18263 -2;18690 -2;19171 -2;19691 -2;19427 -1;19497 -1;20086 -1;20406 -1;20188 -1;20456 -1;20544 -1;20650 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04035 P002.0652;15985 P005.1612;16058 P005.1613;16323 P005.1614;16499 P005.1615;16366 P005.1616;16601 P005.1617;17711 P005.1618;17838 P005.1619;16754 P005.1620;16988 P005.1621;18180 P005.1622;18585 P005.1623;18263 P005.1624;18690 P005.1625;19171 P005.1626;19691 P005.1627;16754 P005.1628;16988 P005.1629;18180 P005.1630;18585 P005.1631;18263 P005.1632;18690 P005.1633;19171 P005.1634;19691 P005.1635;19427 P005.1636;19497 P005.1637;20086 P005.1638;20406 P005.1639;20188 P005.1640;20456 P005.1641;20544 P005.1642;20650 P005.1643"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2712549) 33554432, degreeTerms% "04030 1;04034 -1;16030 -1;16058 -1;16451 -1;16499 -1;16539 -1;16601 -1;17802 -1;17838 -1;16919 -2;16988 -2;18485 -2;18585 -2;18644 -2;18690 -2;19625 -2;19691 -2;19009 -1;19497 -1;20377 -1;20406 -1;20429 -1;20456 -1;20592 -1;20650 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04034 P002.0652;16030 P005.1644;16058 P005.1613;16451 P005.1645;16499 P005.1615;16539 P005.1646;16601 P005.1617;17802 P005.1647;17838 P005.1619;16919 P005.1648;16988 P005.1621;18485 P005.1649;18585 P005.1623;18644 P005.1650;18690 P005.1625;19625 P005.1651;19691 P005.1627;16919 P005.1652;16988 P005.1629;18485 P005.1653;18585 P005.1631;18644 P005.1654;18690 P005.1633;19625 P005.1655;19691 P005.1635;19009 P005.1656;19497 P005.1637;20377 P005.1657;20406 P005.1639;20429 P005.1658;20456 P005.1641;20592 P005.1659;20650 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1051029) 67108864, degreeTerms% "04030 1;04033 -1;16237 -1;16323 -1;16451 -1;16499 -1;17687 -1;17711 -1;17802 -1;17838 -1;18099 -2;18180 -2;18485 -2;18585 -2;19116 -2;19171 -2;19625 -2;19691 -2;20047 -1;20086 -1;20377 -1;20406 -1;20496 -1;20544 -1;20592 -1;20650 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04033 P002.0652;16237 P005.1660;16323 P005.1614;16451 P005.1645;16499 P005.1615;17687 P005.1661;17711 P005.1618;17802 P005.1647;17838 P005.1619;18099 P005.1662;18180 P005.1622;18485 P005.1649;18585 P005.1623;19116 P005.1663;19171 P005.1626;19625 P005.1651;19691 P005.1627;18099 P005.1664;18180 P005.1630;18485 P005.1653;18585 P005.1631;19116 P005.1665;19171 P005.1634;19625 P005.1655;19691 P005.1635;20047 P005.1666;20086 P005.1638;20377 P005.1657;20406 P005.1639;20496 P005.1667;20544 P005.1642;20592 P005.1659;20650 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-254373) 33554432, degreeTerms% "04030 1;04032 -1;16294 -1;16366 -1;16539 -1;16601 -1;17687 -1;17711 -1;17802 -1;17838 -1;18226 -2;18263 -2;18644 -2;18690 -2;19116 -2;19171 -2;19625 -2;19691 -2;20149 -1;20188 -1;20429 -1;20456 -1;20496 -1;20544 -1;20592 -1;20650 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04032 P002.0652;16294 P005.1668;16366 P005.1616;16539 P005.1646;16601 P005.1617;17687 P005.1661;17711 P005.1618;17802 P005.1647;17838 P005.1619;18226 P005.1669;18263 P005.1624;18644 P005.1650;18690 P005.1625;19116 P005.1663;19171 P005.1626;19625 P005.1651;19691 P005.1627;18226 P005.1670;18263 P005.1632;18644 P005.1654;18690 P005.1633;19116 P005.1665;19171 P005.1634;19625 P005.1655;19691 P005.1635;20149 P005.1671;20188 P005.1640;20429 P005.1658;20456 P005.1641;20496 P005.1667;20544 P005.1642;20592 P005.1659;20650 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-521105) 67108864, degreeTerms% "04030 1;04031 -1;16703 -1;16754 -1;16919 -1;16988 -1;18099 -1;18180 -1;18485 -1;18585 -1;18226 -1;18263 -1;18644 -1;18690 -1;19116 -1;19171 -1;19625 -1;19691 -1;18954 -1;19427 -1;19009 -1;19497 -1;20047 -1;20086 -1;20377 -1;20406 -1;20149 -1;20188 -1;20429 -1;20456 -1;20496 -1;20544 -1;20592 -1;20650 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04031 P005.1672;16703 P005.1673;16754 P005.1620;16919 P005.1648;16988 P005.1621;18099 P005.1662;18180 P005.1622;18485 P005.1649;18585 P005.1623;18226 P005.1669;18263 P005.1624;18644 P005.1650;18690 P005.1625;19116 P005.1663;19171 P005.1626;19625 P005.1651;19691 P005.1627;18954 P005.1674;19427 P005.1636;19009 P005.1656;19497 P005.1637;20047 P005.1666;20086 P005.1638;20377 P005.1657;20406 P005.1639;20149 P005.1671;20188 P005.1640;20429 P005.1658;20456 P005.1641;20496 P005.1667;20544 P005.1642;20592 P005.1659;20650 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-521105) 67108864, degreeTerms% "04030 1;04031 -1;16703 -1;16754 -1;16919 -1;16988 -1;18099 -1;18180 -1;18485 -1;18585 -1;18226 -1;18263 -1;18644 -1;18690 -1;19116 -1;19171 -1;19625 -1;19691 -1;18954 -1;19427 -1;19009 -1;19497 -1;20047 -1;20086 -1;20377 -1;20406 -1;20149 -1;20188 -1;20429 -1;20456 -1;20496 -1;20544 -1;20592 -1;20650 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-753333) 67108864, degreeTerms% "00438 1;00444 -1;00983 -1;01655 -1;01654 -1;02386 -1;02490 -1;02998 -1;02995 -1;03505 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00444 P001.0481;00983 P001.0523;01654 P001.0524;01655 P001.0525;02386 P001.0526;02490 P001.0577;02995 P001.0528;02998 P001.0570;03505 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-827783) 33554432, degreeTerms% "00438 1;00440 -1;01236 -1;01655 -1;02179 -1;02386 -1;02694 -1;02998 -1;03259 -1;03505 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00440 P001.0481;01236 P001.0580;01655 P001.0525;02179 P001.0532;02386 P001.0526;02694 P001.0536;02998 P001.0570;03259 P001.0534;03505 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-674395) 67108864, degreeTerms% "00438 1;00441 -1;01230 -1;01654 -1;02179 -1;02386 -1;02691 -1;02995 -1;03259 -1;03505 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00441 P001.0481;01230 P001.0531;01654 P001.0524;02179 P001.0532;02386 P001.0526;02691 P001.0573;02995 P001.0528;03259 P001.0534;03505 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00438 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-476497) 67108864, degreeTerms% "00438 1;00439 -1;01894 -1;02490 -1;02694 -1;02998 -1;02691 -1;02995 -1;03259 -1;03505 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00439 P001.0481;01894 P001.0537;02490 P001.0577;02691 P001.0573;02995 P001.0528;02694 P001.0536;02998 P001.0570;03259 P001.0534;03505 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-719233) 67108864, degreeTerms% "01227 1;01231 -1;04042 -1;04306 -1;05352 -1;05939 -1;05636 -1;06577 -1;08430 -1;09020 -1;06123 -1;06534 -1;08745 -1;09000 -1;09691 -1;10270 -1;10696 -1;10914 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01231 P002.0680;04042 P002.0681;04306 P002.0653;05352 P002.0669;05939 P002.0655;06123 P002.0677;06534 P002.0657;08745 P002.0671;09000 P002.0659;05636 P002.0682;06577 P002.0661;08430 P002.0673;09020 P002.0663;09691 P002.0679;10270 P002.0693;10696 P002.0675;10914 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2203145) 67108864, degreeTerms% "01227 1;01236 -1;04021 -1;04306 -1;05295 -1;05939 -1;06155 -1;06577 -1;08781 -1;09020 -1;05600 -1;06534 -1;08416 -1;09000 -1;09696 -1;10270 -1;10681 -1;10914 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01236 P002.0680;04021 P002.0652;04306 P002.0653;05295 P002.0654;05939 P002.0655;05600 P002.0656;06534 P002.0657;08416 P002.0658;09000 P002.0659;06155 P002.0660;06577 P002.0661;08781 P002.0662;09020 P002.0663;09696 P002.0686;10270 P002.0693;10681 P002.0666;10914 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1482077) 33554432, degreeTerms% "01227 1;01230 -1;04924 -1;05352 -1;05295 -1;05939 -1;08283 -1;08430 -1;08781 -1;09020 -1;08263 -1;08745 -1;08416 -1;09000 -1;10396 -1;10696 -1;10681 -1;10914 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01230 P002.0680;04924 P002.0688;05295 P002.0654;05352 P002.0669;05939 P002.0655;08263 P002.0689;08416 P002.0658;08745 P002.0671;09000 P002.0659;08283 P002.0672;08781 P002.0662;08430 P002.0673;09020 P002.0663;10396 P002.0674;10681 P002.0666;10696 P002.0675;10914 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4535483) 67108864, degreeTerms% "01227 1;01228 -1;05170 -1;05636 -1;06155 -1;06577 -1;08283 -1;08430 -1;08781 -1;09020 -1;09559 -1;09691 -1;09696 -1;10270 -1;10396 -1;10696 -1;10681 -1;10914 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01228 P002.0680;05170 P002.0683;06155 P002.0660;05636 P002.0682;06577 P002.0661;08283 P002.0672;08781 P002.0662;08430 P002.0673;09020 P002.0663;09559 P002.0694;09696 P002.0686;09691 P002.0679;10270 P002.0693;10396 P002.0674;10681 P002.0666;10696 P002.0675;10914 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01227 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-567459) 16777216, degreeTerms% "01227 1;01229 -1;05126 -1;06123 -1;05600 -1;06534 -1;08263 -1;08745 -1;08416 -1;09000 -1;09559 -1;09691 -1;09696 -1;10270 -1;10396 -1;10696 -1;10681 -1;10914 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01229 P002.0680;05126 P002.0676;05600 P002.0656;06123 P002.0677;06534 P002.0657;08263 P002.0689;08416 P002.0658;08745 P002.0671;09000 P002.0659;09559 P002.0694;09696 P002.0686;09691 P002.0679;10270 P002.0693;10396 P002.0674;10681 P002.0666;10696 P002.0675;10914 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1155493) 67108864, degreeTerms% "00975 1;00983 -1;03867 -1;04196 -1;04195 -1;04682 -1;04883 -1;05771 -1;05768 -1;06938 -1;04892 -1;05795 -1;05792 -1;06963 -1;07382 -1;08019 -1;08018 -1;08220 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00983 P001.0523;03867 P001.0538;04195 P001.0539;04196 P001.0540;04682 P001.0541;04883 P001.0578;05768 P001.0543;05771 P001.0574;06938 P001.0545;04892 P001.0546;05792 P001.0547;05795 P001.0575;06963 P001.0549;07382 P001.0550;08018 P001.0551;08019 P001.0552;08220 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-60591) 8388608, degreeTerms% "00975 1;00978 -1;04041 -1;04196 -1;04611 -1;04682 -1;05572 -1;05771 -1;06738 -1;06938 -1;05635 -1;05795 -1;06763 -1;06963 -1;07819 -1;08019 -1;08130 -1;08220 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00978 P001.0523;04041 P001.0562;04196 P001.0540;04611 P001.0555;04682 P001.0541;05572 P001.0563;05771 P001.0574;06738 P001.0557;06938 P001.0545;05635 P001.0564;05795 P001.0575;06763 P001.0559;06963 P001.0549;07819 P001.0565;08019 P001.0552;08130 P001.0561;08220 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-44579) 67108864, degreeTerms% "00975 1;00979 -1;04040 -1;04195 -1;04611 -1;04682 -1;05569 -1;05768 -1;06738 -1;06938 -1;05632 -1;05792 -1;06763 -1;06963 -1;07818 -1;08018 -1;08130 -1;08220 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00979 P001.0523;04040 P001.0554;04195 P001.0539;04611 P001.0555;04682 P001.0541;05569 P001.0556;05768 P001.0543;06738 P001.0557;06938 P001.0545;05632 P001.0558;05792 P001.0547;06763 P001.0559;06963 P001.0549;07818 P001.0560;08018 P001.0551;08130 P001.0561;08220 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-74015) 33554432, degreeTerms% "00975 1;00977 -1;04779 -1;04883 -1;05572 -1;05771 -1;05569 -1;05768 -1;06738 -1;06938 -1;07272 -1;07382 -1;07819 -1;08019 -1;07818 -1;08018 -1;08130 -1;08220 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00977 P001.0523;04779 P001.0567;04883 P001.0578;05569 P001.0556;05768 P001.0543;05572 P001.0563;05771 P001.0574;06738 P001.0557;06938 P001.0545;07272 P001.0568;07382 P001.0550;07818 P001.0560;08018 P001.0551;07819 P001.0565;08019 P001.0552;08130 P001.0561;08220 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00975 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1858077) 67108864, degreeTerms% "00975 1;00976 -1;04831 -1;04892 -1;05635 -1;05795 -1;05632 -1;05792 -1;06763 -1;06963 -1;07272 -1;07382 -1;07819 -1;08019 -1;07818 -1;08018 -1;08130 -1;08220 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00976 P001.0523;04831 P001.0579;04892 P001.0546;05632 P001.0558;05792 P001.0547;05635 P001.0564;05795 P001.0575;06763 P001.0559;06963 P001.0549;07272 P001.0568;07382 P001.0550;07818 P001.0560;08018 P001.0551;07819 P001.0565;08019 P001.0552;08130 P001.0561;08220 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (809495) 67108864, degreeTerms% "04036 1;04042 -1;15986 -1;16059 -1;16324 -1;16500 -1;16368 -1;16604 -1;17712 -1;17840 -1;16755 -1;16990 -1;18181 -1;18587 -1;18265 -1;18693 -1;19175 -1;19696 -1;16764 -1;17001 -1;18186 -1;18593 -1;18270 -1;18699 -1;19181 -1;19703 -1;19414 -1;19484 -1;20090 -1;20409 -1;20193 -1;20460 -1;20545 -1;20651 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04042 P002.0652;15986 P005.1612;16059 P005.1613;16324 P005.1614;16500 P005.1615;16368 P005.1616;16604 P005.1617;17712 P005.1618;17840 P005.1619;16755 P005.1620;16990 P005.1621;18181 P005.1622;18587 P005.1623;18265 P005.1624;18693 P005.1625;19175 P005.1626;19696 P005.1627;16764 P005.1628;17001 P005.1629;18186 P005.1630;18593 P005.1631;18270 P005.1632;18699 P005.1633;19181 P005.1634;19703 P005.1635;19414 P005.1636;19484 P005.1637;20090 P005.1638;20409 P005.1639;20193 P005.1640;20460 P005.1641;20545 P005.1642;20651 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (236633) 33554432, degreeTerms% "04036 1;04041 -1;16028 -1;16059 -1;16452 -1;16500 -1;16541 -1;16604 -1;17804 -1;17840 -1;16921 -1;16990 -1;18487 -1;18587 -1;18647 -1;18693 -1;19630 -1;19696 -1;16927 -1;17001 -1;18493 -1;18593 -1;18660 -1;18699 -1;19637 -1;19703 -1;19001 -1;19484 -1;20380 -1;20409 -1;20433 -1;20460 -1;20593 -1;20651 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04041 P002.0652;16028 P005.1676;16059 P005.1613;16452 P005.1645;16500 P005.1615;16541 P005.1646;16604 P005.1617;17804 P005.1647;17840 P005.1619;16921 P005.1648;16990 P005.1621;18487 P005.1649;18587 P005.1623;18647 P005.1650;18693 P005.1625;19630 P005.1651;19696 P005.1627;16927 P005.1678;17001 P005.1629;18493 P005.1653;18593 P005.1631;18660 P005.1654;18699 P005.1633;19637 P005.1655;19703 P005.1635;19001 P005.1656;19484 P005.1637;20380 P005.1657;20409 P005.1639;20433 P005.1658;20460 P005.1641;20593 P005.1659;20651 P005.1643"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (240765) 8388608, degreeTerms% "04036 1;04040 -1;16238 -1;16324 -1;16452 -1;16500 -1;17688 -1;17712 -1;17804 -1;17840 -1;18100 -1;18181 -1;18487 -1;18587 -1;19120 -1;19175 -1;19630 -1;19696 -1;18105 -1;18186 -1;18493 -1;18593 -1;19126 -1;19181 -1;19637 -1;19703 -1;20051 -1;20090 -1;20380 -1;20409 -1;20497 -1;20545 -1;20593 -1;20651 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04040 P002.0652;16238 P005.1660;16324 P005.1614;16452 P005.1645;16500 P005.1615;17688 P005.1661;17712 P005.1618;17804 P005.1647;17840 P005.1619;18100 P005.1662;18181 P005.1622;18487 P005.1649;18587 P005.1623;19120 P005.1663;19175 P005.1626;19630 P005.1651;19696 P005.1627;18105 P005.1664;18186 P005.1630;18493 P005.1653;18593 P005.1631;19126 P005.1665;19181 P005.1634;19637 P005.1655;19703 P005.1635;20051 P005.1666;20090 P005.1638;20380 P005.1657;20409 P005.1639;20497 P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (586405) 67108864, degreeTerms% "04036 1;04039 -1;16297 -1;16368 -1;16541 -1;16604 -1;17688 -1;17712 -1;17804 -1;17840 -1;18228 -1;18265 -1;18647 -1;18693 -1;19120 -1;19175 -1;19630 -1;19696 -1;18239 -1;18270 -1;18660 -1;18699 -1;19126 -1;19181 -1;19637 -1;19703 -1;20154 -1;20193 -1;20433 -1;20460 -1;20497 -1;20545 -1;20593 -1;20651 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04039 P002.0652;16297 P005.1668;16368 P005.1616;16541 P005.1646;16604 P005.1617;17688 P005.1661;17712 P005.1618;17804 P005.1647;17840 P005.1619;18228 P005.1669;18265 P005.1624;18647 P005.1650;18693 P005.1625;19120 P005.1663;19175 P005.1626;19630 P005.1651;19696 P005.1627;18239 P005.1670;18270 P005.1632;18660 P005.1654;18699 P005.1633;19126 P005.1665;19181 P005.1634;19637 P005.1655;19703 P005.1635;20154 P005.1671;20193 P005.1640;20433 P005.1658;20460 P005.1641;20497 P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (320839) 67108864, degreeTerms% "04036 1;04038 -1;16704 -1;16755 -1;16921 -1;16990 -1;18100 -1;18181 -1;18487 -1;18587 -1;18228 -1;18265 -1;18647 -1;18693 -1;19120 -1;19175 -1;19630 -1;19696 -1;18946 -1;19414 -1;19001 -1;19484 -1;20051 -1;20090 -1;20380 -1;20409 -1;20154 -1;20193 -1;20433 -1;20460 -1;20497 -1;20545 -1;20593 -1;20651 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04038 P002.0652;16704 P005.1673;16755 P005.1620;16921 P005.1648;16990 P005.1621;18100 P005.1662;18181 P005.1622;18487 P005.1649;18587 P005.1623;18228 P005.1669;18265 P005.1624;18647 P005.1650;18693 P005.1625;19120 P005.1663;19175 P005.1626;19630 P005.1651;19696 P005.1627;18946 P005.1674;19414 P005.1636;19001 P005.1656;19484 P005.1637;20051 P005.1666;20090 P005.1638;20380 P005.1657;20409 P005.1639;20154 P005.1671;20193 P005.1640;20433 P005.1658;20460 P005.1641;20497 P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04036 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1039429) 67108864, degreeTerms% "04036 1;04037 -1;16713 -1;16764 -1;16927 -1;17001 -1;18105 -1;18186 -1;18493 -1;18593 -1;18239 -1;18270 -1;18660 -1;18699 -1;19126 -1;19181 -1;19637 -1;19703 -1;18946 -1;19414 -1;19001 -1;19484 -1;20051 -1;20090 -1;20380 -1;20409 -1;20154 -1;20193 -1;20433 -1;20460 -1;20497 -1;20545 -1;20593 -1;20651 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04037 P002.0652;16713 P005.1675;16764 P005.1628;16927 P005.1678;17001 P005.1629;18105 P005.1664;18186 P005.1630;18493 P005.1653;18593 P005.1631;18239 P005.1670;18270 P005.1632;18660 P005.1654;18699 P005.1633;19126 P005.1665;19181 P005.1634;19637 P005.1655;19703 P005.1635;18946 P005.1674;19414 P005.1636;19001 P005.1656;19484 P005.1637;20051 P005.1666;20090 P005.1638;20380 P005.1657;20409 P005.1639;20154 P005.1671;20193 P005.1640;20433 P005.1658;20460 P005.1641;20497 P005.1667;20545 P005.1642;20593 P005.1659;20651 P005.1643"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_123_5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (473165) 67108864, degreeTerms% "01266 1;01270 -1;04049 -1;04317 -1;05359 -1;05957 -1;05629 -1;06570 -1;08437 -1;09027 -1;06148 -1;06569 -1;08787 -1;09026 -1;09684 -1;10263 -1;10703 -1;10927 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01270 P002.0680;04049 P002.0681;04317 P002.0653;05359 P002.0669;05957 P002.0655;06148 P002.0677;06569 P002.0657;08787 P002.0671;09026 P002.0659;05629 P002.0682;06570 P002.0661;08437 P002.0673;09027 P002.0663;09684 P002.0679;10263 P002.0665;10703 P002.0675;10927 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3310599) 67108864, degreeTerms% "01266 1;01271 -1;04048 -1;04317 -1;05358 -1;05957 -1;06149 -1;06570 -1;08788 -1;09027 -1;05628 -1;06569 -1;08436 -1;09026 -1;09683 -1;10263 -1;10702 -1;10927 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01271 P002.0651;04048 P002.0652;04317 P002.0653;05358 P002.0654;05957 P002.0655;05628 P002.0656;06569 P002.0657;08436 P002.0658;09026 P002.0659;06149 P002.0660;06570 P002.0661;08788 P002.0662;09027 P002.0663;09683 P002.0664;10263 P002.0665;10702 P002.0666;10927 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5699157) 67108864, degreeTerms% "01266 1;01269 -1;04935 -1;05359 -1;05358 -1;05957 -1;08290 -1;08437 -1;08788 -1;09027 -1;08289 -1;08787 -1;08436 -1;09026 -1;10409 -1;10703 -1;10702 -1;10927 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01269 P002.0680;04935 P002.0668;05358 P002.0654;05359 P002.0669;05957 P002.0655;08289 P002.0670;08436 P002.0658;08787 P002.0671;09026 P002.0659;08290 P002.0672;08788 P002.0662;08437 P002.0673;09027 P002.0663;10409 P002.0674;10702 P002.0666;10703 P002.0675;10927 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (20329) 2097152, degreeTerms% "01266 1;01267 -1;05156 -1;05629 -1;06149 -1;06570 -1;08290 -1;08437 -1;08788 -1;09027 -1;09552 -1;09684 -1;09683 -1;10263 -1;10409 -1;10703 -1;10702 -1;10927 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01267 P002.0680;05156 P002.0683;06149 P002.0660;05629 P002.0682;06570 P002.0661;08290 P002.0672;08788 P002.0662;08437 P002.0673;09027 P002.0663;09552 P002.0678;09683 P002.0664;09684 P002.0679;10263 P002.0665;10409 P002.0674;10702 P002.0666;10703 P002.0675;10927 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01266 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4985731) 67108864, degreeTerms% "01266 1;01268 -1;05154 -1;06148 -1;05628 -1;06569 -1;08289 -1;08787 -1;08436 -1;09026 -1;09552 -1;09684 -1;09683 -1;10263 -1;10409 -1;10703 -1;10702 -1;10927 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01268 P002.0680;05154 P002.0676;05628 P002.0656;06148 P002.0677;06569 P002.0657;08289 P002.0670;08436 P002.0658;08787 P002.0671;09026 P002.0659;09552 P002.0678;09683 P002.0664;09684 P002.0679;10263 P002.0665;10409 P002.0674;10702 P002.0666;10703 P002.0675;10927 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (682739) 33554432, degreeTerms% "04043 1;04049 -1;15987 -1;16060 -1;16325 -1;16501 -1;16367 -1;16603 -1;17713 -1;17841 -1;16756 -1;16991 -1;18182 -1;18588 -1;18264 -1;18692 -1;19176 -1;19697 -1;16765 -1;17002 -1;18187 -1;18594 -1;18269 -1;18698 -1;19182 -1;19704 -1;19419 -1;19489 -1;20091 -1;20410 -1;20192 -1;20459 -1;20546 -1;20652 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04049 P002.0652;15987 P005.1612;16060 P005.1613;16325 P005.1614;16501 P005.1615;16367 P005.1616;16603 P005.1617;17713 P005.1618;17841 P005.1619;16756 P005.1620;16991 P005.1621;18182 P005.1622;18588 P005.1623;18264 P005.1624;18692 P005.1625;19176 P005.1626;19697 P005.1627;16765 P005.1628;17002 P005.1629;18187 P005.1630;18594 P005.1631;18269 P005.1632;18698 P005.1633;19182 P005.1634;19704 P005.1635;19419 P005.1636;19489 P005.1637;20091 P005.1638;20410 P005.1639;20192 P005.1640;20459 P005.1641;20546 P005.1642;20652 P005.1643"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-369683) 16777216, degreeTerms% "04043 1;04048 -1;16031 -1;16060 -1;16454 -1;16501 -1;16540 -1;16603 -1;17805 -1;17841 -1;16922 -1;16991 -1;18488 -1;18588 -1;18646 -1;18692 -1;19631 -1;19697 -1;16930 -1;17002 -1;18494 -1;18594 -1;18659 -1;18698 -1;19638 -1;19704 -1;19005 -1;19489 -1;20381 -1;20410 -1;20432 -1;20459 -1;20594 -1;20652 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04048 P002.0652;16031 P005.1644;16060 P005.1613;16454 P005.1645;16501 P005.1615;16540 P005.1646;16603 P005.1617;17805 P005.1647;17841 P005.1619;16922 P005.1648;16991 P005.1621;18488 P005.1649;18588 P005.1623;18646 P005.1650;18692 P005.1625;19631 P005.1651;19697 P005.1627;16930 P005.1652;17002 P005.1629;18494 P005.1653;18594 P005.1631;18659 P005.1654;18698 P005.1633;19638 P005.1655;19704 P005.1635;19005 P005.1656;19489 P005.1637;20381 P005.1657;20410 P005.1639;20432 P005.1658;20459 P005.1641;20594 P005.1659;20652 P005.1643"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (333253) 33554432, degreeTerms% "04043 1;04047 -1;16239 -1;16325 -1;16454 -1;16501 -1;17689 -1;17713 -1;17805 -1;17841 -1;18101 -1;18182 -1;18488 -1;18588 -1;19121 -1;19176 -1;19631 -1;19697 -1;18106 -1;18187 -1;18494 -1;18594 -1;19127 -1;19182 -1;19638 -1;19704 -1;20052 -1;20091 -1;20381 -1;20410 -1;20498 -1;20546 -1;20594 -1;20652 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04047 P002.0652;16239 P005.1660;16325 P005.1614;16454 P005.1645;16501 P005.1615;17689 P005.1661;17713 P005.1618;17805 P005.1647;17841 P005.1619;18101 P005.1662;18182 P005.1622;18488 P005.1649;18588 P005.1623;19121 P005.1663;19176 P005.1626;19631 P005.1651;19697 P005.1627;18106 P005.1664;18187 P005.1630;18494 P005.1653;18594 P005.1631;19127 P005.1665;19182 P005.1634;19638 P005.1655;19704 P005.1635;20052 P005.1666;20091 P005.1638;20381 P005.1657;20410 P005.1639;20498 P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-361205) 67108864, degreeTerms% "04043 1;04046 -1;16295 -1;16367 -1;16540 -1;16603 -1;17689 -1;17713 -1;17805 -1;17841 -1;18227 -1;18264 -1;18646 -1;18692 -1;19121 -1;19176 -1;19631 -1;19697 -1;18238 -1;18269 -1;18659 -1;18698 -1;19127 -1;19182 -1;19638 -1;19704 -1;20153 -1;20192 -1;20432 -1;20459 -1;20498 -1;20546 -1;20594 -1;20652 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04046 P002.0652;16295 P005.1668;16367 P005.1616;16540 P005.1646;16603 P005.1617;17689 P005.1661;17713 P005.1618;17805 P005.1647;17841 P005.1619;18227 P005.1669;18264 P005.1624;18646 P005.1650;18692 P005.1625;19121 P005.1663;19176 P005.1626;19631 P005.1651;19697 P005.1627;18238 P005.1670;18269 P005.1632;18659 P005.1654;18698 P005.1633;19127 P005.1665;19182 P005.1634;19638 P005.1655;19704 P005.1635;20153 P005.1671;20192 P005.1640;20432 P005.1658;20459 P005.1641;20498 P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (2836035) 67108864, degreeTerms% "04043 1;04045 -1;16705 -1;16756 -1;16922 -1;16991 -1;18101 -1;18182 -1;18488 -1;18588 -1;18227 -1;18264 -1;18646 -1;18692 -1;19121 -1;19176 -1;19631 -1;19697 -1;18950 -1;19419 -1;19005 -1;19489 -1;20052 -1;20091 -1;20381 -1;20410 -1;20153 -1;20192 -1;20432 -1;20459 -1;20498 -1;20546 -1;20594 -1;20652 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04045 P002.0652;16705 P005.1673;16756 P005.1620;16922 P005.1648;16991 P005.1621;18101 P005.1662;18182 P005.1622;18488 P005.1649;18588 P005.1623;18227 P005.1669;18264 P005.1624;18646 P005.1650;18692 P005.1625;19121 P005.1663;19176 P005.1626;19631 P005.1651;19697 P005.1627;18950 P005.1674;19419 P005.1636;19005 P005.1656;19489 P005.1637;20052 P005.1666;20091 P005.1638;20381 P005.1657;20410 P005.1639;20153 P005.1671;20192 P005.1640;20432 P005.1658;20459 P005.1641;20498 P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04043 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1660317) 67108864, degreeTerms% "04043 1;04044 -1;16714 -1;16765 -1;16930 -1;17002 -1;18106 -1;18187 -1;18494 -1;18594 -1;18238 -1;18269 -1;18659 -1;18698 -1;19127 -1;19182 -1;19638 -1;19704 -1;18950 -1;19419 -1;19005 -1;19489 -1;20052 -1;20091 -1;20381 -1;20410 -1;20153 -1;20192 -1;20432 -1;20459 -1;20498 -1;20546 -1;20594 -1;20652 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04044 P002.0652;16714 P005.1675;16765 P005.1628;16930 P005.1652;17002 P005.1629;18106 P005.1664;18187 P005.1630;18494 P005.1653;18594 P005.1631;18238 P005.1670;18269 P005.1632;18659 P005.1654;18698 P005.1633;19127 P005.1665;19182 P005.1634;19638 P005.1655;19704 P005.1635;18950 P005.1674;19419 P005.1636;19005 P005.1656;19489 P005.1637;20052 P005.1666;20091 P005.1638;20381 P005.1657;20410 P005.1639;20153 P005.1671;20192 P005.1640;20432 P005.1658;20459 P005.1641;20498 P005.1667;20546 P005.1642;20594 P005.1659;20652 P005.1643"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.DegreeTransfer.Extensions.x4_123_5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00076 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-152733) 16777216, degreeTerms% "00076 1;00077 -1;00468 -1;00604 -1;00593 -1;00685 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00077 P001.0443;00468 P001.0483;00593 P001.0482;00604 P001.0479;00685 P001.0602"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00076 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2887481) 67108864, degreeTerms% "00076 1;00080 -1;00294 -1;00604 -1;00532 -1;00685 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00080 P001.0443;00294 P001.0477;00532 P001.0604;00604 P001.0479;00685 P001.0602"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00076 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2160613) 67108864, degreeTerms% "00076 1;00086 -1;00284 -1;00593 -1;00532 -1;00685 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00086 P001.0443;00284 P001.0481;00532 P001.0604;00593 P001.0482;00685 P001.0602"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-390763) 33554432, degreeTerms% "00276 1;00278 -1;01176 -1;01534 -1;02037 -1;02281 -1;02731 -1;02933 -1;03094 -1;03340 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00278 P001.0481;01176 P001.0535;01534 P001.0525;02037 P001.0532;02281 P002.0685;02731 P001.0536;02933 P001.0529;03094 P001.0534;03340 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2825075) 67108864, degreeTerms% "00276 1;00294 -1;00882 -1;01534 -1;01451 -1;02281 -1;02422 -1;02933 -1;02787 -1;03340 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00294 P001.0481;00882 P001.0523;01451 P002.0684;01534 P001.0525;02281 P002.0685;02422 P001.0527;02787 P001.0528;02933 P001.0529;03340 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (228127) 33554432, degreeTerms% "00276 1;00284 -1;01113 -1;02037 -1;01451 -1;02281 -1;02554 -1;03094 -1;02787 -1;03340 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00284 P001.0481;01113 P001.0572;01451 P002.0684;02037 P001.0532;02281 P002.0685;02554 P001.0573;02787 P001.0528;03094 P001.0534;03340 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00276 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-525537) 33554432, degreeTerms% "00276 1;00277 -1;01959 -1;02731 -1;02422 -1;02933 -1;02554 -1;03094 -1;02787 -1;03340 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00277 P001.0481;01959 P001.0537;02422 P001.0527;02554 P001.0573;02787 P001.0528;02731 P001.0536;02933 P001.0529;03094 P001.0534;03340 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-615543) 67108864, degreeTerms% "00462 1;00468 -1;00995 -1;01676 -1;01675 -1;02402 -1;02502 -1;03074 -1;03071 -1;03517 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00468 P001.0481;00995 P001.0523;01675 P001.0524;01676 P001.0525;02402 P001.0526;02502 P001.0527;03071 P001.0528;03074 P001.0570;03517 P001.0605"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-23579) 33554432, degreeTerms% "00462 1;00464 -1;01181 -1;01676 -1;02216 -1;02402 -1;02736 -1;03074 -1;03271 -1;03517 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00464 P001.0481;01181 P001.0580;01676 P001.0525;02216 P001.0532;02402 P001.0526;02736 P001.0581;03074 P001.0570;03271 P001.0606;03517 P001.0605"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (406797) 67108864, degreeTerms% "00462 1;00465 -1;01175 -1;01675 -1;02216 -1;02402 -1;02728 -1;03071 -1;03271 -1;03517 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00465 P001.0481;01175 P001.0531;01675 P001.0524;02216 P001.0532;02402 P001.0526;02728 P001.0533;03071 P001.0528;03271 P001.0606;03517 P001.0605"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00462 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-474257) 33554432, degreeTerms% "00462 1;00463 -1;02021 -1;02502 -1;02736 -1;03074 -1;02728 -1;03071 -1;03271 -1;03517 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00463 P001.0481;02021 P001.0537;02502 P001.0527;02728 P001.0533;03071 P001.0528;02736 P001.0581;03074 P001.0570;03271 P001.0606;03517 P001.0605"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1143203) 67108864, degreeTerms% "01172 1;01176 -1;04055 -1;04277 -1;05373 -1;05910 -1;05671 -1;06640 -1;08444 -1;09054 -1;06110 -1;06513 -1;08717 -1;08974 -1;09738 -1;10251 -1;10710 -1;10895 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01176 P002.0680;04055 P002.0681;04277 P002.0653;05373 P002.0669;05910 P002.0655;06110 P002.0677;06513 P002.0657;08717 P002.0671;08974 P005.1687;05671 P002.0682;06640 P002.0661;08444 P002.0673;09054 P002.0663;09738 P002.0679;10251 P002.0687;10710 P002.0675;10895 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-130037) 67108864, degreeTerms% "01172 1;01181 -1;04002 -1;04277 -1;05267 -1;05910 -1;06194 -1;06640 -1;08844 -1;09054 -1;05586 -1;06513 -1;08396 -1;08974 -1;09670 -1;10251 -1;10660 -1;10895 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01181 P002.0680;04002 P002.0652;04277 P002.0653;05267 P002.0654;05910 P002.0655;05586 P002.0656;06513 P002.0657;08396 P005.1688;08974 P005.1687;06194 P002.0660;06640 P002.0661;08844 P002.0662;09054 P002.0663;09670 P002.0686;10251 P002.0687;10660 P002.0666;10895 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-49761) 16777216, degreeTerms% "01172 1;01175 -1;04907 -1;05373 -1;05267 -1;05910 -1;08300 -1;08444 -1;08844 -1;09054 -1;08230 -1;08717 -1;08396 -1;08974 -1;10377 -1;10710 -1;10660 -1;10895 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01175 P002.0680;04907 P002.0688;05267 P002.0654;05373 P002.0669;05910 P002.0655;08230 P002.0689;08396 P005.1688;08717 P002.0671;08974 P005.1687;08300 P002.0672;08844 P002.0662;08444 P002.0673;09054 P002.0663;10377 P002.0674;10660 P002.0666;10710 P002.0675;10895 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (106039) 33554432, degreeTerms% "01172 1;01173 -1;05212 -1;05671 -1;06194 -1;06640 -1;08300 -1;08444 -1;08844 -1;09054 -1;09579 -1;09738 -1;09670 -1;10251 -1;10377 -1;10710 -1;10660 -1;10895 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01173 P002.0680;05212 P002.0683;06194 P002.0660;05671 P002.0682;06640 P002.0661;08300 P002.0672;08844 P002.0662;08444 P002.0673;09054 P002.0663;09579 P002.0678;09670 P002.0686;09738 P002.0679;10251 P002.0687;10377 P002.0674;10660 P002.0666;10710 P002.0675;10895 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01172 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (192933) 67108864, degreeTerms% "01172 1;01174 -1;05112 -1;06110 -1;05586 -1;06513 -1;08230 -1;08717 -1;08396 -1;08974 -1;09579 -1;09738 -1;09670 -1;10251 -1;10377 -1;10710 -1;10660 -1;10895 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01174 P002.0680;05112 P002.0676;05586 P002.0656;06110 P002.0677;06513 P002.0657;08230 P002.0689;08396 P005.1688;08717 P002.0671;08974 P005.1687;09579 P002.0678;09670 P002.0686;09738 P002.0679;10251 P002.0687;10377 P002.0674;10660 P002.0666;10710 P002.0675;10895 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-26411) 8388608, degreeTerms% "00989 1;00995 -1;03871 -1;04202 -1;04201 -1;04687 -1;04897 -2;05814 -2;05811 -2;07008 -2;07404 -1;08064 -1;08063 -1;08225 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00995 P001.0523;03871 P001.0538;04201 P001.0539;04202 P001.0540;04687 P001.0541;04897 P001.0542;05811 P001.0543;05814 P001.0574;07008 P001.0545;04897 P001.0546;05811 P001.0547;05814 P001.0575;07008 P001.0549;07404 P001.0550;08063 P001.0551;08064 P001.0552;08225 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02416
end
