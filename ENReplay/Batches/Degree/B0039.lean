module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-799428602435510126895125864253861827) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04078, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15992, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16348, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16348, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17699, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17874, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16822, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19233, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16822, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19233, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19910, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19959, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20245, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20245, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20676, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20748, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (622159) 33554432, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04077, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16033, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16066, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16551, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16551, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17852, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17874, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1754), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1755), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19941, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19959, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20711, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20748, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-35307891404106556524440558514157475) 1154697861145493248905740962964176896, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04076, EN.Certificate.DegreeTransfer.P005.m1756), (EN.Certificate.SharedKeys.v16261, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16348, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16551, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17668, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17699, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17852, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17874, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18278, EN.Certificate.DegreeTransfer.P005.m1757), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1754), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19199, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19233, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18278, EN.Certificate.DegreeTransfer.P005.m1758), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1755), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19199, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19233, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20206, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20245, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20657, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20676, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20711, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20748, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-513007) 16777216, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5698696860199510223446241219997821) 494870511919497106673888984127504384, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04075, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16779, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16822, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17118, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18278, EN.Certificate.DegreeTransfer.P005.m1757), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1754), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18278, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18308, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18747, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19199, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19233, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19727, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19769, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19896, EN.Certificate.DegreeTransfer.P005.m1753), (EN.Certificate.SharedKeys.v19910, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19941, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19959, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20206, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20245, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20206, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20245, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20464, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20512, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20657, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20676, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20711, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20748, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (386397) 33554432, #[(⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1324795) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01329, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05517, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06681, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06721, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07232, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07761, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09875, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09917, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6697847) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01328, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04228, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04335, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06227, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06681, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06721, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09104, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07576, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07761, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10318, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2873793) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01327, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05007, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05517, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06227, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06681, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07435, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09104, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09753, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09875, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10945, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-990851) 33554432, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01326, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05025, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06721, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07435, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08363, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09104, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09236, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09769, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09917, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10318, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10945, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-13856399) 67108864, #[(⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01325, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07023, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07232, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07576, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07761, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09753, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09875, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10494, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09769, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09917, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10318, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10543, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10945, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11014, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11214, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11439, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-515581) 4194304, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04085, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15993, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16625, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16817, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18316, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16823, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18310, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19911, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20252, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20677, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20749, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1279470691038922411996194911755829083) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04084, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16034, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16067, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16625, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17853, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18716, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18711, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19942, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20712, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20749, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2214917) 33554432, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16552, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17669, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17853, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18278, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19200, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18279, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18310, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18711, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19201, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20207, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20658, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20677, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20712, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20749, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3683811) 67108864, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04082, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16267, EN.Certificate.DegreeTransfer.P005.m1747), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16625, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17669, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17701, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17853, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17875, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18283, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18316, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18716, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19200, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18284, EN.Certificate.DegreeTransfer.P005.m1749), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19201, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20213, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20252, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20658, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20677, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20712, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20749, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-501839688827462412001212309565095203) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2874, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04081, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16774, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16817, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17112, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18278, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18309, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18710, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18748, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18283, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18316, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18716, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18756, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19200, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19234, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19728, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19770, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19897, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19911, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19942, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20207, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20213, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20252, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20658, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20677, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20712, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20749, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (539151) 8388608, #[(⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04080, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16780, EN.Certificate.DegreeTransfer.P005.m1763), (EN.Certificate.SharedKeys.v16823, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17119, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18279, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18310, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18711, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18749, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18284, EN.Certificate.DegreeTransfer.P005.m1749), (EN.Certificate.SharedKeys.v18317, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18757, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19201, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19235, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19729, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19771, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19897, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19911, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19942, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19960, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20207, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20246, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20465, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20513, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20213, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20252, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20472, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20520, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20658, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20677, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20712, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20749, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_126_5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-740857) 67108864, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00492, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01350, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02579, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02716, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03135, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v01736, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03161, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03244, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03618, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-439863) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00494, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01344, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02570, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02705, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03128, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01736, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03161, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03244, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03618, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (214171) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00504, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01298, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01715, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02570, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03128, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02579, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03135, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03161, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03618, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1674051) 33554432, #[(⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00497, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01435, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01715, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02705, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03128, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02716, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03135, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03244, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03618, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-719853) 33554432, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01350, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04091, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04341, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05524, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06688, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06734, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08377, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09264, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07262, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07807, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09896, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10522, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09945, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10578, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11039, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11446, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-558775) 8388608, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01349, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04233, EN.Certificate.DegreeTransfer.P002.m0760), (EN.Certificate.SharedKeys.v04341, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06234, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06688, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06290, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06734, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09117, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09264, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07611, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07807, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10299, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10522, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10353, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10578, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11221, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11446, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (7147) 33554432, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01348, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04999, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05524, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06234, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06688, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07417, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08377, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09117, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09264, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09750, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09896, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10299, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10522, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10942, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11039, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11221, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11446, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2384097) 67108864, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01347, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05043, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06290, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06734, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07417, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08377, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09117, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09264, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09791, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09945, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10353, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10578, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10942, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11039, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11221, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11446, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2393287) 16777216, #[(⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01346, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07056, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07262, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07611, EN.Certificate.DegreeTransfer.P002.m0764), (EN.Certificate.SharedKeys.v07807, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09750, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09896, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10299, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10522, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09791, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09945, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10353, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10578, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10942, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11039, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11221, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11446, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-248093223292716351966524139189719497) 6928187166872959493434445777785061376, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04091, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15994, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16068, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16351, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16620, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16627, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17703, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17879, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16824, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18313, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18321, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16824, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18313, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18321, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19913, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19963, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20249, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20517, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20256, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20525, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20681, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20750, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (213038404224986638999799045609844013) 6928187166872959493434445777785061376, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04090, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16035, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16068, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16553, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16620, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16561, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16627, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17855, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17879, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18713, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18722, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18713, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18722, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19945, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19963, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20469, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20517, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20477, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20525, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20713, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20750, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1336098505327440363658655048346080975) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04089, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16263, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16351, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16553, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16620, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17670, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17703, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17855, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17879, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18280, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18313, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18713, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19205, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18280, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18313, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18713, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19205, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20210, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20249, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20469, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20517, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20662, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20681, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20713, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20750, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (585747) 67108864, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04088, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16270, EN.Certificate.DegreeTransfer.P005.m1747), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16561, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16627, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17670, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17703, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17855, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17879, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18288, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18321, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18722, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19205, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18288, EN.Certificate.DegreeTransfer.P005.m1749), (EN.Certificate.SharedKeys.v18321, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18722, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19205, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20217, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20256, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20477, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20525, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20662, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20681, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20713, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20750, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (973524830441891945557758095306739001) 13856374333745918986868891555570122752, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04087, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16781, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16824, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17121, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17183, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18280, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18313, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18713, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18753, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18288, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18321, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18722, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18762, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19205, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19239, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19734, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19776, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19899, EN.Certificate.DegreeTransfer.P005.m1753), (EN.Certificate.SharedKeys.v19913, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19945, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19963, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20210, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20249, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20469, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20517, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20217, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20256, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20477, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20525, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20662, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20681, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20713, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20750, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (4714955) 67108864, #[(⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (449061) 8388608, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 3]⟩, -1), (⟨5, 62, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00516, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01371, EN.Certificate.DegreeTransfer.P002.m0752), (EN.Certificate.SharedKeys.v02673, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02618, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03185, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v01749, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03190, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03196, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03634, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (59133) 4194304, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 62, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00518, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01365, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02612, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02667, EN.Certificate.DegreeTransfer.P002.m0755), (EN.Certificate.SharedKeys.v03178, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01749, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03190, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03196, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03634, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6719873) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00520, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01360, EN.Certificate.DegreeTransfer.P002.m0756), (EN.Certificate.SharedKeys.v01743, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02667, EN.Certificate.DegreeTransfer.P002.m0755), (EN.Certificate.SharedKeys.v03178, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02618, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03185, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v03196, EN.Certificate.DegreeTransfer.P002.m0754), (EN.Certificate.SharedKeys.v03634, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2756389) 67108864, #[(⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, 1), (⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00523, EN.Certificate.DegreeTransfer.P002.m0757), (EN.Certificate.SharedKeys.v01356, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01743, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02612, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03178, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02673, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03185, EN.Certificate.DegreeTransfer.P002.m0753), (EN.Certificate.SharedKeys.v03190, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03634, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3117215) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01371, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04097, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04348, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05538, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06702, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05566, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06728, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08391, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09271, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07268, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07814, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09903, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10529, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09938, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10571, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11046, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11453, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6650027) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01370, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04237, EN.Certificate.DegreeTransfer.P005.m1764), (EN.Certificate.SharedKeys.v04348, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06248, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06702, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06276, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06728, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09124, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09271, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07615, EN.Certificate.DegreeTransfer.P005.m1765), (EN.Certificate.SharedKeys.v07814, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10306, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10529, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10346, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10571, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11228, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11453, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-805123) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01369, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05011, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05538, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06248, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06702, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07429, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08391, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09124, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09271, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09757, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09903, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10306, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10529, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10952, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11046, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11228, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11453, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7173313) 67108864, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01368, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05029, EN.Certificate.DegreeTransfer.P005.m1766), (EN.Certificate.SharedKeys.v05566, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06276, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06728, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07429, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08391, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09124, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09271, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09784, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v09938, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10346, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10571, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10952, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11046, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11228, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11453, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-9411751) 33554432, #[(⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01367, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07063, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07268, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07615, EN.Certificate.DegreeTransfer.P005.m1765), (EN.Certificate.SharedKeys.v07814, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09757, EN.Certificate.DegreeTransfer.P002.m0758), (EN.Certificate.SharedKeys.v09903, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10306, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10529, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09784, EN.Certificate.DegreeTransfer.P002.m0759), (EN.Certificate.SharedKeys.v09938, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10346, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10571, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10952, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11046, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11228, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11453, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1401285918283083279584901319067) 10141204801825835211973625643008, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04097, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15995, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16069, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16353, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16622, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16357, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16626, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17705, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17880, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16825, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18314, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18320, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16825, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18314, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18320, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19914, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19964, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20250, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20518, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20255, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20524, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20682, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20751, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (14087704943387243701646658595) 5070602400912917605986812821504, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04096, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16036, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16069, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16555, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16622, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16559, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16626, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17856, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17880, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18714, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18721, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18714, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18721, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19946, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19964, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20470, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20518, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20476, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20524, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20714, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20751, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6247337391244393716114782762689) 141976867225561692967630759002112, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04095, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16265, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16353, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16555, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16622, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17671, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17705, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17856, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17880, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18281, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18314, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18714, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19206, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18281, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18314, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18714, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19206, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20211, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20250, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20470, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20518, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20663, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20682, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20714, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20751, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (473557) 16777216, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04094, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16268, EN.Certificate.DegreeTransfer.P005.m1747), (EN.Certificate.SharedKeys.v16357, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16559, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16626, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17671, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17705, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17856, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17880, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18287, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18320, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18721, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19206, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18287, EN.Certificate.DegreeTransfer.P005.m1749), (EN.Certificate.SharedKeys.v18320, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18721, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19206, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20216, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20255, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20476, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20524, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20663, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20682, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20714, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20751, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (8347653) 67108864, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04093, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16782, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16825, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17122, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17184, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18281, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18314, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18714, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18754, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18287, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18320, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18721, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18761, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19206, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19240, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19735, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19777, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19900, EN.Certificate.DegreeTransfer.P005.m1753), (EN.Certificate.SharedKeys.v19914, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19946, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19964, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20211, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20250, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20470, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20518, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20216, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20255, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20476, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20524, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20663, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20682, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20714, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20751, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (8347653) 67108864, #[(⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (886365) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01387, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04353, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08423, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09277, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07220, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07754, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11052, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11459, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-6855331) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01386, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04250, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04353, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09129, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09277, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07569, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07754, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11234, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11459, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-110277) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01385, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05050, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07472, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08423, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09129, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09277, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09764, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10961, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11052, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11234, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11459, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-110277) 67108864, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2581357) 16777216, #[(⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01384, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07016, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07220, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07569, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07754, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09764, EN.Certificate.DegreeTransfer.P002.m0749), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09764, EN.Certificate.DegreeTransfer.P002.m0750), (EN.Certificate.SharedKeys.v09952, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0748), (EN.Certificate.SharedKeys.v10585, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10961, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11052, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11234, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11459, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-119165) 8388608, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17881, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19241, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19778, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16827, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19246, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19784, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19915, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19965, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20683, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20752, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-631) 65536, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04102, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16038, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16070, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17857, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17881, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19736, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19778, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18723, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18723, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19784, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19940, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19965, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20715, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20752, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1574531) 33554432, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P005.m1756), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17672, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17710, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17857, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17881, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18282, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19207, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19241, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19736, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19778, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18289, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18723, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19212, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19246, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19784, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20664, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20683, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20715, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20752, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1574531) 33554432, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1262456682616719137945440273047179729) 24288266630011289939358529204009304064, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04100, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16773, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17111, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18282, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18282, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18322, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18763, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19207, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19241, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19736, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19778, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19895, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19915, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19940, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19965, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20664, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20683, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20715, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20752, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2601747) 67108864, #[(⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04099, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16784, EN.Certificate.DegreeTransfer.P005.m1763), (EN.Certificate.SharedKeys.v16827, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18289, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18723, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18289, EN.Certificate.DegreeTransfer.P005.m1768), (EN.Certificate.SharedKeys.v18328, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18723, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18770, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19212, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19246, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19742, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19784, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19895, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19915, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19940, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19965, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20218, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20257, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20478, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20526, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20664, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20683, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20715, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20752, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_126_5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5443713) 67108864, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04108, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15997, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16071, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17711, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17882, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16818, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19242, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16818, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19242, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19916, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19966, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20684, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20753, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-374367861610513466066210656315501187) 6928187166872959493434445777785061376, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04107, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16039, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16071, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17858, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17882, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17113, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17113, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1767), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19941, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19966, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20716, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20753, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-343955) 8388608, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04106, EN.Certificate.DegreeTransfer.P005.m1756), (EN.Certificate.SharedKeys.v16272, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16564, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17673, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17711, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17858, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17882, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18284, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19208, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19242, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18284, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19208, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19242, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20219, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20665, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20684, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20716, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20753, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-343955) 8388608, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (580529947144434440013784718371504685) 13856374333745918986868891555570122752, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04105, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16775, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16818, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17113, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18284, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18284, EN.Certificate.DegreeTransfer.P005.m1761), (EN.Certificate.SharedKeys.v18323, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18717, EN.Certificate.DegreeTransfer.P005.m1759), (EN.Certificate.SharedKeys.v18764, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19208, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19242, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19737, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19779, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19896, EN.Certificate.DegreeTransfer.P005.m1762), (EN.Certificate.SharedKeys.v19916, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19941, EN.Certificate.DegreeTransfer.P005.m1760), (EN.Certificate.SharedKeys.v19966, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20219, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20219, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20258, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20479, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20527, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20665, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20684, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20716, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20753, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (1405803) 33554432, #[(⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7869, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7932, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7933, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02544
end
