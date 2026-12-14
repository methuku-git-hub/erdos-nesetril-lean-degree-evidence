module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import EN.Certificate.ReplayMin.Minimum2
public import ENReplay.Keys.P000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P012
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (110569) 4194304, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03885, EN.Certificate.DegreeTransfer.P004.m1516), (EN.Certificate.SharedKeys.v16219, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16403, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17657, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17672, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17737, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17757, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17979, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18034, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18045, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18968, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18999, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17985, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18040, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18049, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18973, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19004, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18984, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19949, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-380551968913934927683683651165771415) 8096088876670429979786176401336434688, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2417, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03884, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v16224, EN.Certificate.DegreeTransfer.P004.m1517), (EN.Certificate.SharedKeys.v16408, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16276, EN.Certificate.DegreeTransfer.P004.m1510), (EN.Certificate.SharedKeys.v16460, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v17979, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18034, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18045, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v17979, EN.Certificate.DegreeTransfer.P004.m1518), (EN.Certificate.SharedKeys.v18034, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18045, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18968, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18999, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17661, EN.Certificate.DegreeTransfer.P004.m1519), (EN.Certificate.SharedKeys.v17745, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17675, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17763, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v18984, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v18984, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19949, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (41341) 4194304, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03883, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v16227, EN.Certificate.DegreeTransfer.P004.m1521), (EN.Certificate.SharedKeys.v16412, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1512), (EN.Certificate.SharedKeys.v16463, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v17985, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18040, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18049, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v17985, EN.Certificate.DegreeTransfer.P004.m1522), (EN.Certificate.SharedKeys.v18040, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18049, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18973, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19004, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17661, EN.Certificate.DegreeTransfer.P004.m1519), (EN.Certificate.SharedKeys.v17745, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17675, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17763, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v18984, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v18984, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19949, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-11997061) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00062, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00150, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00348, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00348, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00623, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00200, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00348, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00502, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00623, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-3213741) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00139 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1107393) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00152, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00739, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v00906, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00906, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01543, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00963, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01562, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01562, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01793, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-4036605) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 29, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 63, 1, 3, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00140, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00833, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00963, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01314, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01562, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01314, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01562, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01712, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01793, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (170183) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00143, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00767, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00906, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01295, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01543, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01314, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01562, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01712, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01793, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (170183) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00830 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-750781) 33554432, #[(⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 923, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00837, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03821, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04034, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04106, EN.Certificate.DegreeTransfer.P004.m1523), (EN.Certificate.SharedKeys.v04605, EN.Certificate.DegreeTransfer.P004.m1524), (EN.Certificate.SharedKeys.v04800, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05316, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05591, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04800, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05316, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05591, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07165, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07538, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07687, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08051, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-222179) 8388608, #[(⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 954, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00833, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03891, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v04034, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04523, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04605, EN.Certificate.DegreeTransfer.P004.m1524), (EN.Certificate.SharedKeys.v05024, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05316, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06267, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05024, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05316, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06267, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07448, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07538, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07851, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08051, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-209527) 4194304, #[(⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00832, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03932, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04106, EN.Certificate.DegreeTransfer.P004.m1523), (EN.Certificate.SharedKeys.v04523, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04605, EN.Certificate.DegreeTransfer.P004.m1524), (EN.Certificate.SharedKeys.v05423, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05591, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06267, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05423, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05591, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06267, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07603, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07687, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07851, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08051, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (837737) 33554432, #[(⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00831, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04710, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04800, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05024, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05316, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05423, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05591, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06267, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06519, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07047, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07165, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07448, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07538, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07603, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07687, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07851, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08051, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (837737) 33554432, #[(⟨5, 29, 2, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03888 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-638848302280585338095639853909) 10141204801825835211973625643008, #[(⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03892, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v15960, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16030, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16272, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16272, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17673, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17758, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16410, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16461, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16410, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16461, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17746, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17764, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19465, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19465, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19975, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-1551019454701880103126183574045) 20282409603651670423947251286016, #[(⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03891, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v15963, EN.Certificate.DegreeTransfer.P004.m1508), (EN.Certificate.SharedKeys.v16030, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16404, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16404, EN.Certificate.DegreeTransfer.P004.m1509), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17738, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17758, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16277, EN.Certificate.DegreeTransfer.P004.m1510), (EN.Certificate.SharedKeys.v16461, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16277, EN.Certificate.DegreeTransfer.P004.m1512), (EN.Certificate.SharedKeys.v16461, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17676, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17764, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19016, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19016, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19978, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-4694155) 67108864, #[(⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03890, EN.Certificate.DegreeTransfer.P004.m1516), (EN.Certificate.SharedKeys.v16220, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16272, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16404, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16451, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17658, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17673, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17738, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17758, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17980, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18969, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17980, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18969, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18985, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19465, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19016, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19950, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19975, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19978, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-4694155) 67108864, #[(⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03888 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1796109) 67108864, #[(⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03889, EN.Certificate.DegreeTransfer.P004.m1526), (EN.Certificate.SharedKeys.v16225, EN.Certificate.DegreeTransfer.P004.m1517), (EN.Certificate.SharedKeys.v16410, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16277, EN.Certificate.DegreeTransfer.P004.m1510), (EN.Certificate.SharedKeys.v16461, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v17980, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v17980, EN.Certificate.DegreeTransfer.P004.m1518), (EN.Certificate.SharedKeys.v18035, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18046, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18420, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18969, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17662, EN.Certificate.DegreeTransfer.P004.m1519), (EN.Certificate.SharedKeys.v17746, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17676, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17764, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v18985, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19465, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19016, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v18985, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19465, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19016, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19504, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19950, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19975, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19978, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19996, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (1796109) 67108864, #[(⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00266 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2879735) 67108864, #[(⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00268, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00858, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01271, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01406, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02200, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01936, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02200, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02768, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03084, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-2879735) 67108864, #[(⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 7, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00268, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00858, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01271, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01406, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02200, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01936, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02200, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02768, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03084, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-1729893) 67108864, #[(⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 6, 7, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00267, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01065, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01406, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01936, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02200, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02545, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02768, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02768, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03084, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-1729893) 67108864, #[(⟨4, 13, 2, 3, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 6, 7, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00267, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01065, EN.Certificate.DegreeTransfer.P001.m0475), (EN.Certificate.SharedKeys.v01406, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01936, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02200, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02545, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02768, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02768, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03084, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-1644129) 67108864, #[(⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00853, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03896, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v04048, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04530, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04618, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05035, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05330, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06295, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06547, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05054, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05358, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06330, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06582, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07466, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07556, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07858, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08058, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-3968441) 67108864, #[(⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00858, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03827, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04048, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04113, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04618, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04807, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05330, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05612, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06547, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04826, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05358, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05640, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06582, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07186, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07556, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07703, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08058, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (1255665) 16777216, #[(⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00851, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04724, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04807, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05035, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05330, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05437, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05612, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06295, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06547, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07068, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07186, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07466, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07556, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07619, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07703, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07858, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08058, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-3295307) 33554432, #[(⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00850, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04737, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04826, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05054, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05358, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05461, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05640, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06330, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06582, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07068, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07186, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07466, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07556, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07619, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07703, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07858, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08058, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-6932585) 67108864, #[(⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00852, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03939, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04113, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04530, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04618, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05437, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05612, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06295, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06547, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05461, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05640, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06330, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06582, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07619, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07703, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07858, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08058, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-34283187177628303018495571935) 5070602400912917605986812821504, #[(⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03896, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v15961, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16031, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16273, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16453, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16405, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16453, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18036, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18421, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18037, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16406, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18041, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1527), (EN.Certificate.SharedKeys.v18042, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18426, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17740, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19997, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-453735) 67108864, #[(⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03896, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v15961, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16031, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16273, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16453, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16405, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16453, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18036, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18421, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18037, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16406, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18041, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1527), (EN.Certificate.SharedKeys.v18042, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18426, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17740, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19997, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (-54842049028834490897678408997745) 3833375415090165710126030493057024, #[(⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2417, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03895, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v16221, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16273, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16405, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16453, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17659, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17740, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17981, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18036, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18036, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18421, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18972, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17982, EN.Certificate.DegreeTransfer.P004.m1528), (EN.Certificate.SharedKeys.v18041, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18037, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1527), (EN.Certificate.SharedKeys.v18976, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18972, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19951, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19997, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-342707) 67108864, #[(⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03894, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v16222, EN.Certificate.DegreeTransfer.P004.m1529), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16406, EN.Certificate.DegreeTransfer.P004.m1509), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17659, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17740, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17982, EN.Certificate.DegreeTransfer.P004.m1518), (EN.Certificate.SharedKeys.v18037, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18041, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18972, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17986, EN.Certificate.DegreeTransfer.P004.m1522), (EN.Certificate.SharedKeys.v18042, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18042, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18426, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18976, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18976, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19951, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19997, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-960091) 67108864, #[(⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2417, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03895, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v16221, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16273, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16405, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16453, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17659, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17740, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17981, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18036, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18036, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18421, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18972, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17982, EN.Certificate.DegreeTransfer.P004.m1528), (EN.Certificate.SharedKeys.v18041, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18037, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1527), (EN.Certificate.SharedKeys.v18976, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18972, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19951, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19997, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-342707) 67108864, #[(⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03894, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v16222, EN.Certificate.DegreeTransfer.P004.m1529), (EN.Certificate.SharedKeys.v16274, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16406, EN.Certificate.DegreeTransfer.P004.m1509), (EN.Certificate.SharedKeys.v16454, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17659, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17674, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17740, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17760, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17982, EN.Certificate.DegreeTransfer.P004.m1518), (EN.Certificate.SharedKeys.v18037, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18041, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18422, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18972, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v19003, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19447, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19486, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17986, EN.Certificate.DegreeTransfer.P004.m1522), (EN.Certificate.SharedKeys.v18042, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18042, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18426, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18976, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18976, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19452, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19007, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19491, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19951, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19976, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19997, EN.Certificate.DegreeTransfer.P004.m1489)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-2727333) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00008, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00040, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00087, EN.Certificate.DegreeTransfer.P001.m0443)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-3272373) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00010, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00034, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00087, EN.Certificate.DegreeTransfer.P001.m0443)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (3072231) 67108864, #[(⟨3, 3, 0, 0, #[0, 2, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 3, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00025, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00174, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00286, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00478, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00583, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-6523407) 67108864, #[(⟨3, 3, 0, 0, #[0, 2, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00023, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00227, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00404, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00478, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00583, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-3856159) 33554432, #[(⟨3, 3, 0, 0, #[0, 2, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00035, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00124, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00286, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00404, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00583, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-3194705) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00218, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01017, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01963, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01423, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02244, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02518, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-1333287) 16777216, #[(⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00227, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00866, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01240, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01903, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02151, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01423, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02244, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (229061) 16777216, #[(⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00237, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00807, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01240, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01374, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02151, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01963, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02244, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-7619453) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00221, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01075, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01374, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01903, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02151, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02518, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-1142761) 16777216, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00040, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00130, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00295, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00412, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-5716127) 67108864, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00034, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00177, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00295, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00486, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-5784317) 33554432, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00236, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00412, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00486, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00598, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def row0 : WeightedRow := ⟨mkRat (12465) 8388608, #[(⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00174, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00762, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01115, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01840, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02039, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01291, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02045, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02638, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03026, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-619961) 33554432, #[(⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00169, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01016, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01845, EN.Certificate.DegreeTransfer.P001.m0607), (EN.Certificate.SharedKeys.v01291, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02045, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02517, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02624, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02638, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03026, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-9253) 1048576, #[(⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00178, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00757, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v01115, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01279, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02039, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01845, EN.Certificate.DegreeTransfer.P001.m0607), (EN.Certificate.SharedKeys.v02045, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02624, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03026, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (3242493) 33554432, #[(⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00171, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01004, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01279, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01840, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02039, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02517, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02624, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02638, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03026, EN.Certificate.DegreeTransfer.P001.m0459)]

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

noncomputable def row4 : WeightedRow := ⟨mkRat (388025) 33554432, #[(⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01017, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03902, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04215, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05072, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05827, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06055, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06387, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08621, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08891, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09540, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09986, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P001.m0624)]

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-1270305) 67108864, #[(⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01016, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03953, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04215, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05176, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05827, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05973, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08543, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05483, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06387, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08315, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08891, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09604, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P001.m0624)]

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

noncomputable def row6 : WeightedRow := ⟨mkRat (2141457) 67108864, #[(⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01015, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04699, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05072, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05176, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05827, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07014, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08543, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07039, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08621, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08315, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08891, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09760, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09986, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P001.m0624)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (4304797) 67108864, #[(⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01014, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04942, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05973, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07014, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08543, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09494, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09540, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09604, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09760, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09986, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P001.m0624)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-2506957) 33554432, #[(⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01013, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04988, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06055, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05483, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06387, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07039, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08621, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08315, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08891, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09494, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09540, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09604, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09711, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09760, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09986, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10034, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10183, EN.Certificate.DegreeTransfer.P001.m0624)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-613305) 33554432, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00130, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00730, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00883, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00944, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00944, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01779, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row10 : WeightedRow := ⟨mkRat (2416069) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00123, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00756, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00883, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01278, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01278, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01698, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01779, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row11 : WeightedRow := ⟨mkRat (1690271) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00120, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00805, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00944, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01278, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01526, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01373, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01621, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01698, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01779, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row12 : WeightedRow := ⟨mkRat (1690271) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00753 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-112157) 67108864, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00762, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03797, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03969, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04072, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04562, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04753, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05215, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04753, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05215, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07131, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07499, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07651, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08024, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-881299) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00755, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03901, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04072, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04494, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04562, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05413, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06210, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05413, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06210, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07567, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07651, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07824, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08024, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-326573) 16777216, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00758, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03874, EN.Certificate.DegreeTransfer.P004.m1531), (EN.Certificate.SharedKeys.v03969, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04494, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04562, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04991, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05215, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06210, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04991, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05215, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06210, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07409, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07499, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07824, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08024, EN.Certificate.DegreeTransfer.P001.m0500)]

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
