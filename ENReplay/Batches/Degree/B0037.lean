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

noncomputable def row0 : WeightedRow := ⟨mkRat (-779499) 67108864, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04028, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16029, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16057, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16498, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16538, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17837, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16917, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16986, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18484, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18584, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16929, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16999, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18491, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18591, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18696, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19008, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19496, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20376, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20405, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20649, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-222877) 67108864, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04027, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16236, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16498, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17686, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17837, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18098, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18179, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18484, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18584, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19115, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18104, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18185, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18491, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18591, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20046, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20085, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20376, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20405, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20543, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20649, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (842727) 67108864, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04026, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16293, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16538, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17686, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17801, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17837, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19115, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18237, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18268, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18696, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20148, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20543, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20649, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-18051) 8388608, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04025, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16701, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16751, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16917, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16986, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18098, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18179, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18484, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18584, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19115, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19170, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19624, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19690, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18953, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19426, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19008, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19496, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20046, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20085, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20376, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20405, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20148, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20543, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20649, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (114373) 8388608, #[(⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04024, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16712, EN.Certificate.DegreeTransfer.P005.m1675), (EN.Certificate.SharedKeys.v16763, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16929, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16999, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18104, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18185, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18491, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18591, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18237, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18268, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18657, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18696, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19122, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19177, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19632, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19698, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18953, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19426, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19008, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19496, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20046, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20085, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20376, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20405, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20148, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20187, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20428, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20455, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20495, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20543, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20591, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20649, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-2353865) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00967, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03862, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04188, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04189, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04676, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v04871, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05754, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05757, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04871, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05754, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05757, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07364, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07990, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07991, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08205, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-655751) 16777216, #[(⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00963, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04034, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04189, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04605, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04676, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05558, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05757, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06719, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05558, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05757, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06719, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07791, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07991, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08115, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08205, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-122047) 8388608, #[(⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00964, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04033, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04188, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04605, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04676, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05555, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05754, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06719, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05555, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05754, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06719, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07790, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07990, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08115, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08205, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (606729) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00962, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04767, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04871, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05555, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05754, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05558, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05757, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06719, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06919, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07254, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07364, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07790, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07990, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07791, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07991, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08115, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08205, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (606729) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04030 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2973853) 67108864, #[(⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04035, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15985, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16058, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16323, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16499, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17711, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17838, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16754, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16988, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18180, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16754, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16988, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18180, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19427, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19497, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20086, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20406, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20188, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20544, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20650, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-2712549) 33554432, #[(⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04034, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16030, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16058, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16499, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16539, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17838, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16919, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16988, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18485, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16919, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16988, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18485, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19009, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19497, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20377, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20406, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20650, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-1051029) 67108864, #[(⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04033, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16237, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16323, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16499, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17687, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17711, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17838, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18099, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18180, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18485, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18099, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18180, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18485, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20047, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20086, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20377, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20406, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20496, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20544, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20650, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-254373) 33554432, #[(⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04032, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16294, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16539, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16601, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17687, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17711, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17802, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17838, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18226, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18226, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20149, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20188, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20496, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20544, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20650, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-521105) 67108864, #[(⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04031, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16703, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16754, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16919, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16988, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18099, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18180, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18485, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18585, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18226, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18263, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18690, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19116, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19171, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19625, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19691, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18954, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19427, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19009, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19497, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20047, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20086, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20377, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20406, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20149, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20188, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20429, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20456, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20496, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20544, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20592, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20650, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-521105) 67108864, #[(⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-753333) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00444, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00983, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01654, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01655, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02386, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02490, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02995, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02998, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03505, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-827783) 33554432, #[(⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00440, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01236, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01655, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02179, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02386, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02694, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02998, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03259, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03505, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-674395) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00441, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01230, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01654, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02179, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02386, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02691, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02995, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03259, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03505, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-476497) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00439, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01894, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02490, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02691, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02995, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02694, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02998, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03259, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03505, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-719233) 67108864, #[(⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01231, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04042, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04306, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05352, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05939, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06123, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06534, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08745, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09000, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05636, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06577, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08430, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09020, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09691, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10270, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10696, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10914, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (2203145) 67108864, #[(⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01236, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04021, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04306, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05295, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05939, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05600, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06534, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08416, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09000, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06155, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06577, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08781, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09020, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09696, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10270, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10681, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10914, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-1482077) 33554432, #[(⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01230, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04924, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05295, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05352, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05939, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08263, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08416, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08745, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09000, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08283, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08781, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08430, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09020, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10396, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10681, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10696, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10914, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-4535483) 67108864, #[(⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01228, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05170, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06155, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05636, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06577, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08283, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08781, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08430, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09020, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09559, EN.Certificate.DegreeTransfer.P002.m0694), (EN.Certificate.SharedKeys.v09696, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09691, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10270, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10396, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10681, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10696, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10914, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-567459) 16777216, #[(⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01229, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05126, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05600, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06123, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06534, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08263, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08416, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08745, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09000, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09559, EN.Certificate.DegreeTransfer.P002.m0694), (EN.Certificate.SharedKeys.v09696, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09691, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10270, EN.Certificate.DegreeTransfer.P002.m0693), (EN.Certificate.SharedKeys.v10396, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10681, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10696, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10914, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-1155493) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00983, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03867, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04195, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04196, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04682, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04883, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05768, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05771, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06938, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04892, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05792, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05795, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06963, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07382, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v08018, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08019, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08220, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-60591) 8388608, #[(⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00978, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04041, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04196, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04611, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04682, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05572, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05771, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06738, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06938, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05635, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05795, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06763, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06963, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07819, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08019, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08130, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08220, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-44579) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00979, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04040, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04195, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04611, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04682, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05569, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05768, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06738, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06938, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05632, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05792, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06763, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06963, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07818, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08018, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08130, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08220, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-74015) 33554432, #[(⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 663, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00977, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04779, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04883, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05569, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05768, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05572, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05771, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06738, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06938, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07272, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07382, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07818, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08018, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07819, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08019, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08130, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08220, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-1858077) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00976, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04831, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04892, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05632, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05792, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05635, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05795, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06763, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06963, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07272, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07382, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07818, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08018, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07819, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08019, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08130, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08220, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (809495) 67108864, #[(⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04042, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15986, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16059, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16324, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16500, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16368, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16604, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17712, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17840, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16755, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16990, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18181, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18587, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18265, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18693, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19175, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19696, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16764, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v17001, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18186, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18593, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18270, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18699, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19181, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19703, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19414, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19484, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20090, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20409, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20193, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20460, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20545, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20651, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (236633) 33554432, #[(⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04041, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16028, EN.Certificate.DegreeTransfer.P005.m1676), (EN.Certificate.SharedKeys.v16059, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16452, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16500, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16541, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16604, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17804, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17840, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16921, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16990, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18487, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18587, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18647, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18693, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19630, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19696, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16927, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v17001, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18493, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18593, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18660, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18699, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19637, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19703, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19001, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19484, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20380, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20409, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20433, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20460, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20593, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20651, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (240765) 8388608, #[(⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04040, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16238, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16324, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16452, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16500, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17688, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17712, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17804, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17840, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18100, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18181, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18487, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18587, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19120, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19175, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19630, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19696, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18105, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18186, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18493, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18593, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19126, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19181, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19637, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19703, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20051, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20090, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20380, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20409, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20497, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20545, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20593, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20651, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (586405) 67108864, #[(⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04039, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16297, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16368, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16541, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16604, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17688, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17712, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17804, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17840, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18228, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18265, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18647, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18693, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19120, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19175, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19630, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19696, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18239, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18270, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18660, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18699, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19126, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19181, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19637, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19703, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20154, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20193, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20433, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20460, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20497, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20545, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20593, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20651, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (320839) 67108864, #[(⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04038, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16704, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16755, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16921, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16990, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18100, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18181, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18487, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18587, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18228, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18265, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18647, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18693, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19120, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19175, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19630, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19696, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18946, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19414, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19001, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19484, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20051, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20090, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20380, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20409, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20154, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20193, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20433, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20460, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20497, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20545, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20593, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20651, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-1039429) 67108864, #[(⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04037, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16713, EN.Certificate.DegreeTransfer.P005.m1675), (EN.Certificate.SharedKeys.v16764, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16927, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v17001, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18105, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18186, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18493, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18593, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18239, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18270, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18660, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18699, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19126, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19181, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19637, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19703, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18946, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19414, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19001, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19484, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20051, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20090, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20380, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20409, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20154, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20193, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20433, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20460, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20497, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20545, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20593, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20651, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (473165) 67108864, #[(⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01270, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04049, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04317, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05359, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05957, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06148, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06569, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08787, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09026, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05629, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06570, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08437, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09027, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09684, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10263, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10703, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10927, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-3310599) 67108864, #[(⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01271, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v04048, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04317, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05358, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05957, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05628, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06569, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08436, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v09026, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06149, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06570, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08788, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09027, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09683, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10263, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10702, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10927, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-5699157) 67108864, #[(⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01269, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04935, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05358, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05359, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05957, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08289, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08436, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08787, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09026, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08290, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08788, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08437, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09027, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10409, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10702, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10703, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10927, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (20329) 2097152, #[(⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01267, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05156, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06149, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05629, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06570, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08290, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08788, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08437, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09027, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09552, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09683, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09684, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10263, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10409, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10702, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10703, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10927, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-4985731) 67108864, #[(⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01268, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05154, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05628, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06148, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06569, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08289, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08436, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08787, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09026, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09552, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09683, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09684, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10263, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10409, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10702, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10703, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10927, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (682739) 33554432, #[(⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04049, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15987, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16060, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16501, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16367, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16603, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17713, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17841, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16756, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16991, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18182, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18588, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18264, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18692, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19176, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19697, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16765, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18187, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18594, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18269, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18698, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19182, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19704, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19419, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19489, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20091, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20410, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20192, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20459, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20546, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20652, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-369683) 16777216, #[(⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04048, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16031, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16060, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16501, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16540, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16603, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17805, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17841, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16922, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16991, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18488, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18588, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18646, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18692, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19631, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19697, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16930, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18494, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18594, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18659, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18698, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19638, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19704, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19005, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19489, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20381, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20410, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20432, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20459, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20594, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20652, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (333253) 33554432, #[(⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04047, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16239, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16325, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16501, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17689, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17713, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17805, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17841, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18101, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18182, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18488, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18588, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19121, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19176, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19631, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19697, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18106, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18187, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18494, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18594, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19127, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19182, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19638, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19704, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20052, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20091, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20381, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20410, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20498, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20546, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20594, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20652, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-361205) 67108864, #[(⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04046, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16295, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16367, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16540, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16603, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17689, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17713, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17805, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17841, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18227, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18264, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18646, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18692, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19121, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19176, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19631, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19697, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18238, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18269, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18659, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18698, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19127, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19182, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19638, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19704, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20153, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20192, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20432, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20459, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20498, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20546, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20594, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20652, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (2836035) 67108864, #[(⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04045, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16705, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16756, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16922, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16991, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18101, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18182, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18488, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18588, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18227, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18264, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18646, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18692, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19121, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19176, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19631, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19697, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18950, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19419, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19005, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19489, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20052, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20091, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20381, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20410, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20153, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20192, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20432, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20459, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20498, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20546, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20594, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20652, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-1660317) 67108864, #[(⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04044, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16714, EN.Certificate.DegreeTransfer.P005.m1675), (EN.Certificate.SharedKeys.v16765, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16930, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v17002, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18106, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18187, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18494, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18594, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18238, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18269, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18659, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18698, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19127, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19182, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19638, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19704, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18950, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19419, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19005, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19489, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20052, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20091, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20381, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20410, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20153, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20192, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20432, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20459, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20498, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20546, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20594, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20652, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-152733) 16777216, #[(⟨3, 7, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00077, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00468, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00593, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00604, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00685, EN.Certificate.DegreeTransfer.P001.m0602)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-2887481) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 2]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00080, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00294, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00532, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00604, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00685, EN.Certificate.DegreeTransfer.P001.m0602)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-2160613) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 2]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00086, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00284, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00532, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00593, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00685, EN.Certificate.DegreeTransfer.P001.m0602)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-390763) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00278, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01176, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01534, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02037, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02281, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02731, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02933, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03094, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03340, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-2825075) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00294, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00882, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01451, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01534, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02281, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02422, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02787, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02933, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03340, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (228127) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00284, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01113, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01451, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02037, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02281, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02554, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02787, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03094, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03340, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-525537) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00277, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01959, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02422, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02554, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02787, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02731, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02933, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03094, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03340, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-615543) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00468, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00995, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01675, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01676, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02402, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02502, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v03071, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03074, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03517, EN.Certificate.DegreeTransfer.P001.m0605)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-23579) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00464, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01181, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01676, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02216, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02402, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02736, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03074, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03271, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03517, EN.Certificate.DegreeTransfer.P001.m0605)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (406797) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00465, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01175, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01675, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02216, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02402, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02728, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03071, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03271, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03517, EN.Certificate.DegreeTransfer.P001.m0605)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-474257) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00463, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02021, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02502, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02728, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03071, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02736, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03074, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03271, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03517, EN.Certificate.DegreeTransfer.P001.m0605)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-1143203) 67108864, #[(⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01176, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04055, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04277, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05373, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05910, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06110, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06513, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08717, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08974, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v05671, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06640, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08444, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09054, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09738, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10251, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10710, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10895, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-130037) 67108864, #[(⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01181, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04002, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04277, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05267, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05910, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05586, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06513, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08396, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08974, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v06194, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06640, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08844, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09054, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09670, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10251, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10660, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10895, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-49761) 16777216, #[(⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01175, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04907, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05267, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05373, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05910, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08230, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08396, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08717, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08974, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v08300, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08844, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08444, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09054, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10377, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10660, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10710, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10895, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (106039) 33554432, #[(⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01173, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05212, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06194, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05671, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06640, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08300, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08844, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08444, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09054, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09579, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09670, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09738, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10251, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10377, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10660, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10710, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10895, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (192933) 67108864, #[(⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01174, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05112, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05586, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06110, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06513, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08230, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08396, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08717, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08974, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v09579, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09670, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09738, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10251, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10377, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10660, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10710, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10895, EN.Certificate.DegreeTransfer.P002.m0667)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-26411) 8388608, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00995, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03871, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04201, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04202, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04687, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04897, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05811, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04897, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05811, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07404, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08225, EN.Certificate.DegreeTransfer.P001.m0553)]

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
