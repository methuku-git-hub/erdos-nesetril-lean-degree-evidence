module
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

noncomputable def row0 : WeightedRow := ⟨mkRat (-28061) 8388608, #[(⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00911, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04798, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04870, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05513, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05714, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05593, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05756, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06678, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06878, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07229, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07339, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07726, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07926, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07759, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07959, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08081, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08171, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-157545) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04010, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15981, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16053, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16313, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16493, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17707, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17833, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16753, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16987, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18173, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18577, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18262, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18689, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16759, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16994, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18174, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18578, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19428, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19498, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20080, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20400, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20540, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20646, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (90379) 67108864, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04009, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16026, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16053, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16445, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16493, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16534, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17833, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16918, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16987, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18477, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18577, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18689, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16925, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16994, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18478, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18578, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19010, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19498, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20371, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20400, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20646, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-559451) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04008, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16232, EN.Certificate.DegreeTransfer.P005.m1685), (EN.Certificate.SharedKeys.v16313, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16445, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16493, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17707, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17833, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18092, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18173, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18477, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18577, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18093, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18174, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18478, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18578, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19109, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20041, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20080, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20371, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20400, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20540, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20646, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-322471) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04007, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16289, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16534, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16595, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17707, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17833, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18225, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18262, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18689, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19109, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20143, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20540, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20646, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-849271) 33554432, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04006, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16702, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16753, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16918, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16987, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18092, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18173, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18477, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18577, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18225, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18262, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18689, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19108, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19163, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19616, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19682, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18955, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19428, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19010, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19498, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20041, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20080, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20371, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20400, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20143, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20540, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20646, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-354271) 67108864, #[(⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04005, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16708, EN.Certificate.DegreeTransfer.P005.m1675), (EN.Certificate.SharedKeys.v16759, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16925, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16994, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18093, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18174, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18478, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18578, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18232, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18651, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19109, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19164, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19617, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19683, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18955, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19428, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19010, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19498, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20041, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20080, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20371, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20400, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20143, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20182, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20423, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20450, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20492, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20540, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20588, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20646, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (270851) 16777216, #[(⟨3, 7, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00098, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00395, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00558, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00657, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00705, EN.Certificate.DegreeTransfer.P001.m0480)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (18789) 16777216, #[(⟨3, 7, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 2, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00099, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00388, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00555, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00657, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00705, EN.Certificate.DegreeTransfer.P001.m0480)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-1100527) 67108864, #[(⟨3, 7, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00105, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00316, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00555, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00558, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00705, EN.Certificate.DegreeTransfer.P001.m0480)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-654281) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00372, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01215, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01592, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02095, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02333, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02749, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03009, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03202, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03448, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-12893) 2097152, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00388, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00931, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01508, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01592, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02333, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02463, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02884, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03009, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03448, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (786079) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00378, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01129, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01508, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02095, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02333, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02588, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02884, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03202, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03448, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-34961) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00371, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01996, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02463, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02588, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02884, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02749, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03009, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03202, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03448, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-420755) 33554432, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00395, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00938, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01517, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01597, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02342, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02473, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02898, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03018, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03460, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-873411) 33554432, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00388, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01216, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01597, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02104, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02342, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02750, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03018, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03214, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03460, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-1377197) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00391, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01133, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01517, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02104, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02342, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02597, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02898, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03214, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03460, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (14401) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00387, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02003, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02473, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02597, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02898, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02750, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v03018, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03214, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03460, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-303035) 67108864, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01215, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04016, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04296, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05289, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05929, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06129, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06541, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08738, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08993, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05608, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06542, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08410, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08994, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09705, EN.Certificate.DegreeTransfer.P002.m0692), (EN.Certificate.SharedKeys.v10274, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10675, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10908, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (505993) 33554432, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01216, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04015, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04296, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05288, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05929, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05607, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06541, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08409, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08993, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06130, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06542, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08739, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08994, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09703, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10274, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10674, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10908, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-61505) 16777216, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01214, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04912, EN.Certificate.DegreeTransfer.P002.m0690), (EN.Certificate.SharedKeys.v05288, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05289, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05929, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08249, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08409, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08738, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08993, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08252, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08739, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08410, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08994, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10390, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10674, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10675, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10908, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-2379383) 67108864, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01212, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05142, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06130, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05608, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06542, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08252, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08739, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08410, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08994, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09585, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09703, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09705, EN.Certificate.DegreeTransfer.P002.m0692), (EN.Certificate.SharedKeys.v10274, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10390, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10674, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10675, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10908, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-201933) 33554432, #[(⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01213, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05140, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05607, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06129, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06541, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08249, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08409, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08738, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08993, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09585, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09703, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09705, EN.Certificate.DegreeTransfer.P002.m0692), (EN.Certificate.SharedKeys.v10274, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10390, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10674, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10675, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10908, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-59679) 16777216, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00938, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03851, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04147, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04172, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04661, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04876, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05728, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04876, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05728, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07352, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07945, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07978, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08193, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-504211) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00931, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04015, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04172, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04581, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04661, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05607, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06706, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05607, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06706, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07778, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07978, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08103, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08193, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (1473793) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00934, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03989, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04147, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04581, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04661, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05527, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05728, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06706, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05527, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05728, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06706, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07745, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07945, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08103, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08193, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (8475) 4194304, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00930, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04812, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04876, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05527, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05728, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05607, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05777, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06706, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06906, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07242, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07352, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07745, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07945, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07778, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07978, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08103, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08193, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (8475) 4194304, #[(⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04011 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-725113) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04016, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15982, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16054, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16314, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16494, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16363, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16598, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17708, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17835, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16760, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18175, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18267, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16760, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18175, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18267, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19415, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19485, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20083, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20403, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20186, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20454, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20541, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20647, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-97305) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04015, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16027, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16054, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16446, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16494, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16536, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16598, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17797, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17835, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16926, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18480, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18654, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16926, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18480, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18654, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19002, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19485, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20374, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20403, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20427, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20454, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20589, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20647, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (567905) 67108864, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04014, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16233, EN.Certificate.DegreeTransfer.P005.m1685), (EN.Certificate.SharedKeys.v16314, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16446, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16494, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17682, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17708, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17797, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17835, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18094, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18175, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18480, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19113, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18094, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18175, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18480, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19113, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20044, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20083, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20374, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20403, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20493, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20541, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20589, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20647, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (82703) 33554432, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04013, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16292, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16363, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16536, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16598, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17682, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17708, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17797, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17835, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18234, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18267, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18654, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19113, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18234, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18267, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18654, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19113, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20147, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20186, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20427, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20454, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20493, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20541, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20589, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20647, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (1199) 8388608, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04012, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16709, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16760, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16926, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16996, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18094, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18175, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18480, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18580, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18234, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18267, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18654, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18695, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19113, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19168, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19622, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19688, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18947, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19415, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19002, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19485, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20044, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20083, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20374, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20403, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20147, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20186, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20427, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20454, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20493, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20541, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20589, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20647, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (1199) 8388608, #[(⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00429 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (725115) 16777216, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00431, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01237, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01650, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02174, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02381, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02689, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02993, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03251, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03497, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (789341) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00440, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00978, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01645, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01650, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02381, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02482, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02981, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02993, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03497, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (6305057) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00434, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01226, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01645, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02174, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02381, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02677, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02981, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03251, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03497, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (503377) 8388608, #[(⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00430, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01890, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02482, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02677, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02981, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02689, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02993, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03251, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03497, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-284055) 16777216, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01237, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04022, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04307, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05296, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05940, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05601, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06535, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08417, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09001, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06154, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06576, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08780, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09019, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09698, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10269, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10682, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10915, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-733249) 33554432, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01236, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04041, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04307, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05351, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05940, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06124, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06535, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08746, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09001, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05635, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06576, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08429, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09019, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09690, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10269, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10695, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10915, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-3693815) 67108864, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01235, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04925, EN.Certificate.DegreeTransfer.P002.m0690), (EN.Certificate.SharedKeys.v05296, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05351, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05940, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08266, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08417, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08746, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09001, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08282, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08780, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08429, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09019, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10397, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10682, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10695, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10915, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-120367) 33554432, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01234, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05128, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05601, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06124, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06535, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08266, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08417, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08746, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09001, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09558, EN.Certificate.DegreeTransfer.P002.m0694), (EN.Certificate.SharedKeys.v09698, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09690, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10269, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10397, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10682, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10695, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10915, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-508257) 67108864, #[(⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01233, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05168, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06154, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05635, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06576, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08282, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08780, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08429, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09019, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09558, EN.Certificate.DegreeTransfer.P002.m0694), (EN.Certificate.SharedKeys.v09698, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09690, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10269, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10397, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10682, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10695, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10915, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-1099347) 33554432, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04022, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15983, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16056, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16315, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16496, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16362, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16597, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17709, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17836, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16761, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18176, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18266, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16761, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18176, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18266, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19420, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19490, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20084, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20404, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20185, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20453, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20542, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20648, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (158975) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04021, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16028, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16056, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16448, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16496, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16535, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16597, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17798, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17836, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16927, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18481, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18653, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16927, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18481, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18653, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19006, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19490, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20375, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20404, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20426, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20453, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20590, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20648, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (1402609) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04020, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16235, EN.Certificate.DegreeTransfer.P005.m1685), (EN.Certificate.SharedKeys.v16315, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16448, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16496, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17684, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17709, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17798, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17836, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18095, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18176, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18481, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19114, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18095, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18176, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18481, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19114, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20045, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20084, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20375, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20404, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20494, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20542, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20590, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20648, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (858815) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04019, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16290, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16362, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16535, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16597, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17684, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17709, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17798, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17836, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18233, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18266, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18653, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19114, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18233, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18266, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18653, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19114, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20146, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20185, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20426, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20453, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20494, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20542, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20590, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20648, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (2815049) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04018, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16710, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16761, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16927, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18095, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18176, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18481, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18233, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18266, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18653, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19114, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18951, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19420, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19006, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19490, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20045, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20084, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20375, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20404, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20146, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20185, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20426, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20453, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20494, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20542, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20590, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20648, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (2815049) 67108864, #[(⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04018, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16710, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16761, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16927, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16997, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18095, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18176, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18481, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18581, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18233, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18266, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18653, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18694, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19114, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19169, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19623, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19689, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18951, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19420, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19006, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19490, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20045, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20084, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20375, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20404, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20146, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20185, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20426, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20453, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20494, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20542, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20590, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20648, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-209603) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00420, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00955, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01633, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01634, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02370, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02433, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02940, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02943, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03477, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (57507) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00416, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01257, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01634, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02163, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02370, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02639, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02943, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03231, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03477, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (14473) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00417, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01256, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01633, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02163, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02370, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02636, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02940, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03231, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03477, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-517595) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00415, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01841, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02433, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02636, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02940, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02639, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02943, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03231, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03477, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-126815) 8388608, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01258, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04029, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04313, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05345, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05953, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08423, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09007, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06167, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06618, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08871, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09080, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09672, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (1550407) 67108864, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01257, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04066, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04313, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05953, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06142, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09007, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05649, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06618, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08470, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09080, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-685763) 33554432, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01256, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04930, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05345, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05953, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08278, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08423, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09007, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08318, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08871, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08470, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09080, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10404, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (261701) 8388608, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01255, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05149, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06142, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08278, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08423, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08767, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09007, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09540, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09672, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10404, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (276255) 16777216, #[(⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01254, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05175, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06167, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05649, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06618, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08318, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08871, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08470, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09080, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09540, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09672, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10404, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10689, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10723, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10922, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-936341) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00955, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03857, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04184, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04672, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v04855, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05742, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05745, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06913, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04888, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05782, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05783, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06944, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07359, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07984, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07985, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08200, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-512899) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00950, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04028, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04184, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04600, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04672, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05544, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05745, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06713, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06913, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05621, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05783, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06744, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06944, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07785, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07985, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08110, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08200, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (908263) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00951, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04027, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04600, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04672, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05541, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05742, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06713, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06913, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05618, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05782, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06744, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06944, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07784, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07984, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08110, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08200, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (263781) 16777216, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00949, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04754, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04855, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05541, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05742, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05544, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05745, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06713, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06913, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07249, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07359, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07784, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07984, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07785, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07985, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08110, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08200, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (139893) 8388608, #[(⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00948, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04819, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04888, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05618, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05782, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05621, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05783, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06744, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06944, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07249, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07359, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07784, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07984, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07785, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07985, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08110, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08200, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-2231639) 67108864, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04029, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15984, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16057, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16498, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17837, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16751, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16986, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18179, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18584, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16763, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16999, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18185, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18591, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18268, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18696, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19426, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19496, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20085, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20405, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20543, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20649, EN.Certificate.DegreeTransfer.P005.m1643)]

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
