module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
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
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayMin.Minimum2
public import ENReplay.Keys.P000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-375307) 16777216, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00757, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04699, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04755, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05412, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05542, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06211, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07014, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07132, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07410, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07500, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07566, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07650, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07825, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08025, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1069435) 67108864, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00758, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03900, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04495, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04564, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05412, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05542, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06211, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05412, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05542, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06211, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07566, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07650, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07825, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08025, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1413806735556894457820441489768823971) 48576533260022579878717058408018608128, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03875, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v15956, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16022, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17667, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17751, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16398, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16398, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17732, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17751, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19971, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19993, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-976591) 33554432, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03875, EN.Certificate.DegreeTransfer.P004.m1457), (EN.Certificate.SharedKeys.v15956, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16022, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17667, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17751, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16398, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16398, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17732, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17751, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19971, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19993, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (75551567364566981953577428364374981) 12144133315005644969679264602004652032, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03874, EN.Certificate.DegreeTransfer.P004.m1490), (EN.Certificate.SharedKeys.v16214, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16398, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17653, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17667, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17732, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17751, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17975, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18962, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17975, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18962, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18962, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19947, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19971, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19971, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19993, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (417497) 67108864, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03873 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (417497) 67108864, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03874, EN.Certificate.DegreeTransfer.P004.m1490), (EN.Certificate.SharedKeys.v16214, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16398, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17653, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17667, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17732, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17751, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17975, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18962, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17975, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18019, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18406, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18962, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18962, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19435, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v18993, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19474, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19947, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19971, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19971, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19993, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (417497) 67108864, #[(⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7091, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7154, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7807, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00058 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (517033) 16777216, #[(⟨3, 3, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 2]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00064, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00155, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00350, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00357, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00625, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00058 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1703501) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00059, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00209, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00357, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00504, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00625, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00058 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5345857) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00061, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00202, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00350, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00504, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00625, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2341749) 33554432, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00213, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00784, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01160, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01327, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02084, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01883, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02126, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02658, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03047, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-10572087) 67108864, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00209, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00800, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01160, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01862, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02084, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01348, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02126, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02713, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03047, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1167515) 67108864, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00208, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01036, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01327, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01862, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02084, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02536, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02658, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02713, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03047, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00206 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-179447) 33554432, #[(⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00207, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01049, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01883, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01348, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02126, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02536, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02658, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02713, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03047, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-180127) 33554432, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00796, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03881, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v03996, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04507, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04588, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05007, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06253, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05007, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06253, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07435, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07525, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07838, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08038, EN.Certificate.DegreeTransfer.P001.m0500)]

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

end EN.Certificate.ReplayDegreeRows.Rows01792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1190373) 67108864, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00800, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03809, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03996, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04089, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04588, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04774, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05577, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04774, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05577, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07152, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07525, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07674, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08038, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1540641) 33554432, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00794, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04718, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04774, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05007, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05253, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05445, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05577, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06253, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07034, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07152, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07435, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07525, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07590, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07674, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07838, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08038, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1540641) 33554432, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00793 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1030009) 67108864, #[(⟨5, 29, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00795, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03913, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04089, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04507, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04588, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05445, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05577, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06253, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05445, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05577, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06253, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06505, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07590, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07674, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07838, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08038, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1889791) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00155, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00743, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00909, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00918, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01546, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00959, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01559, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01566, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01796, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (106235) 16777216, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00146, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00779, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00918, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01298, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01546, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01318, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01566, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01715, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01796, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1543727) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00149, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00770, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00909, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01298, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01546, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01311, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01559, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01715, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01796, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00144 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-12607) 33554432, #[(⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00145, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00825, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00959, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01311, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01559, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01318, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01566, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01715, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01796, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4198549) 67108864, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00784, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03804, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03984, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04576, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04762, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05232, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05549, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06470, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04768, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05239, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05556, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06477, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07139, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07507, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07657, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08032, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (495015) 16777216, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00779, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03880, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v03984, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04501, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04576, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04999, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05232, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06218, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06470, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05006, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05239, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06225, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06477, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07417, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07507, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07832, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08032, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-90711) 4194304, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00778, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03907, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04083, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04501, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04576, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05418, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05549, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06218, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06470, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05424, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05556, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06225, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06477, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07573, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07657, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07832, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08032, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1454663) 67108864, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00777, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04704, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04762, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04999, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05232, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05418, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05549, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06218, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06470, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07021, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07139, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07417, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07507, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07573, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07657, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07832, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08032, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00775 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3685) 8388608, #[(⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00776, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04711, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04768, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05006, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05239, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05424, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05556, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06225, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06477, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07021, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07139, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07417, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07507, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07573, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07657, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07832, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08032, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-44524954436271321188552799476542403) 866023395859119936679305722223132672, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03881, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v15957, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16024, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17669, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17753, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16400, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16441, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18021, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18021, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18994, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19475, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16401, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16442, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18022, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18022, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18995, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19476, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17735, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17755, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19972, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19994, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1376735) 67108864, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03880, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v15958, EN.Certificate.DegreeTransfer.P004.m1508), (EN.Certificate.SharedKeys.v16024, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16399, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16399, EN.Certificate.DegreeTransfer.P004.m1509), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17733, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17753, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16263, EN.Certificate.DegreeTransfer.P004.m1510), (EN.Certificate.SharedKeys.v16441, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18023, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18023, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v19436, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19475, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1512), (EN.Certificate.SharedKeys.v16442, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18024, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18024, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19437, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19476, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17670, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17755, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19973, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19994, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_121_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (39551888218947687735708502026896051) 866023395859119936679305722223132672, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03879, EN.Certificate.DegreeTransfer.P004.m1516), (EN.Certificate.SharedKeys.v16215, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16399, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17654, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17669, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17733, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17753, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17976, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18021, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18023, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18963, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18994, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19436, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19475, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17977, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18022, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18024, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18964, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v18995, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19437, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19476, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18967, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19948, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19972, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19973, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19994, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3064909) 67108864, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03879, EN.Certificate.DegreeTransfer.P004.m1516), (EN.Certificate.SharedKeys.v16215, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16262, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16399, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16439, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17654, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17669, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17733, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17753, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17976, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18021, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18023, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18963, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18994, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19436, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19475, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17977, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18022, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18024, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18964, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v18995, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19437, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19476, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18967, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19948, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19972, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19973, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19994, EN.Certificate.DegreeTransfer.P004.m1489)]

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
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-81330625921448175152122562275757281) 13856374333745918986868891555570122752, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03878, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v16216, EN.Certificate.DegreeTransfer.P004.m1517), (EN.Certificate.SharedKeys.v16400, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16263, EN.Certificate.DegreeTransfer.P004.m1510), (EN.Certificate.SharedKeys.v16441, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v17976, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18021, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18023, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v17976, EN.Certificate.DegreeTransfer.P004.m1518), (EN.Certificate.SharedKeys.v18021, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18023, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18408, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18963, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18994, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19436, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19475, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17655, EN.Certificate.DegreeTransfer.P004.m1519), (EN.Certificate.SharedKeys.v17735, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17670, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17755, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v18967, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v18967, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19948, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19972, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19973, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19994, EN.Certificate.DegreeTransfer.P004.m1489)]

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
  DegreeReuse.fromVerified 4 ⟨121, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03876 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1318555) 67108864, #[(⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2417, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03877, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v16217, EN.Certificate.DegreeTransfer.P004.m1521), (EN.Certificate.SharedKeys.v16401, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1512), (EN.Certificate.SharedKeys.v16442, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v17977, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18022, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18024, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v17977, EN.Certificate.DegreeTransfer.P004.m1522), (EN.Certificate.SharedKeys.v18022, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18024, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18409, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v18964, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v18995, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19437, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19476, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17655, EN.Certificate.DegreeTransfer.P004.m1519), (EN.Certificate.SharedKeys.v17735, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17670, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17755, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v18967, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v18967, EN.Certificate.DegreeTransfer.P004.m1520), (EN.Certificate.SharedKeys.v19441, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v18998, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19480, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19948, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19972, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19973, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19994, EN.Certificate.DegreeTransfer.P004.m1489)]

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
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1387853) 8388608, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[0, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00003, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00037, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00078, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00002 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3070777) 33554432, #[(⟨2, 1, 0, 0, #[0, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00021, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00078, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00029 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-151243) 8388608, #[(⟨3, 3, 0, 0, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 2]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00039, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00128, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00291, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00416, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00597, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00029 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-81959) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 3]⟩, -1), (⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00030, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00244, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00416, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00485, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00597, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00029 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2697) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 2]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00033, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00172, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00291, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00485, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00597, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (260321) 16777216, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00248, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00821, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01257, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01385, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v02163, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01973, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02258, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02734, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03068, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-342467) 33554432, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00244, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00874, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01257, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01915, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02163, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v01427, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02258, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02782, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03068, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-725839) 8388608, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00243, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01091, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01385, EN.Certificate.DegreeTransfer.P001.m0518), (EN.Certificate.SharedKeys.v01915, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02163, EN.Certificate.DegreeTransfer.P001.m0516), (EN.Certificate.SharedKeys.v02520, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02734, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02782, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03068, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00241 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1414907) 16777216, #[(⟨4, 13, 2, 2, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00242, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01010, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01973, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01427, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02258, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02520, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02734, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02782, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03068, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-683649) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00870, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03887, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v04066, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04542, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04635, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05050, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06400, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05050, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06400, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07472, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07562, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07864, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1983607) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00874, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03832, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04066, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04119, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04635, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04838, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05682, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04838, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05682, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07212, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07562, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07709, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0500)]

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
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (364479) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00868, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04744, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04838, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05050, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05393, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05480, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05682, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06400, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07094, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07212, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07472, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07562, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07625, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07709, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07864, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (364479) 33554432, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows01824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00867 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1155601) 67108864, #[(⟨5, 29, 4, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 956, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00869, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03952, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04119, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04542, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04635, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05480, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05682, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06400, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05480, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05682, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06400, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06652, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07625, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07709, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07864, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2216971) 33554432, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00037, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00126, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00289, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00411, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2741103) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00289, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00027 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6878987) 67108864, #[(⟨3, 3, 0, 0, #[1, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00235, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00411, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00595, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5285) 1048576, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00128, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00728, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v00878, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00943, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01522, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00950, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01525, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01625, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01777, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1629953) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00116, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00816, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00950, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01277, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01525, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01377, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01625, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01696, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01777, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1223381) 67108864, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00121, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00751, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00878, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01274, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01522, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01277, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01525, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01696, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01777, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00115 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1236503) 33554432, #[(⟨4, 7, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 7, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00118, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00804, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00943, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01274, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01522, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01377, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01625, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01696, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01777, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2948881) 67108864, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00821, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03815, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04028, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P004.m1523), (EN.Certificate.SharedKeys.v04600, EN.Certificate.DegreeTransfer.P004.m1524), (EN.Certificate.SharedKeys.v04787, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05309, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05584, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06512, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04820, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05344, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05619, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06554, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07159, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07532, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07681, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08045, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1143851) 33554432, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00816, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03886, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v04028, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04518, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04600, EN.Certificate.DegreeTransfer.P004.m1524), (EN.Certificate.SharedKeys.v05017, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05309, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06260, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06512, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05049, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05344, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06302, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06554, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07442, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07532, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07845, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08045, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1750623) 67108864, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00815, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03926, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P004.m1523), (EN.Certificate.SharedKeys.v04518, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04600, EN.Certificate.DegreeTransfer.P004.m1524), (EN.Certificate.SharedKeys.v05411, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05584, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06260, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06512, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05451, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05619, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06302, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06554, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07597, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07681, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07845, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08045, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (848127) 16777216, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00814, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04698, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04787, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05017, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05309, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05411, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05584, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06260, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06512, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07041, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07159, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07442, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07532, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07597, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07681, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07845, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08045, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00812 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (821579) 67108864, #[(⟨5, 29, 2, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00813, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04730, EN.Certificate.DegreeTransfer.P004.m1525), (EN.Certificate.SharedKeys.v04820, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05049, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05344, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05451, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05619, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06302, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06554, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07041, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07159, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07442, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07532, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07597, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07681, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07845, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08045, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-58333750677549919419255753061488647) 1734876187857949281382752086000664576, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03887, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v15959, EN.Certificate.DegreeTransfer.P004.m1458), (EN.Certificate.SharedKeys.v16029, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1462), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17672, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17757, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16408, EN.Certificate.DegreeTransfer.P004.m1466), (EN.Certificate.SharedKeys.v16460, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18034, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18034, EN.Certificate.DegreeTransfer.P004.m1470), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v18999, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16412, EN.Certificate.DegreeTransfer.P004.m1474), (EN.Certificate.SharedKeys.v16463, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18040, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18040, EN.Certificate.DegreeTransfer.P004.m1478), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19004, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17745, EN.Certificate.DegreeTransfer.P004.m1482), (EN.Certificate.SharedKeys.v17763, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1486), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_121_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1832463728855939956123889652129937319) 24288266630011289939358529204009304064, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03886, EN.Certificate.DegreeTransfer.P004.m1507), (EN.Certificate.SharedKeys.v15962, EN.Certificate.DegreeTransfer.P004.m1508), (EN.Certificate.SharedKeys.v16029, EN.Certificate.DegreeTransfer.P004.m1459), (EN.Certificate.SharedKeys.v16403, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v16403, EN.Certificate.DegreeTransfer.P004.m1509), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P004.m1463), (EN.Certificate.SharedKeys.v17737, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17757, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v16276, EN.Certificate.DegreeTransfer.P004.m1510), (EN.Certificate.SharedKeys.v16460, EN.Certificate.DegreeTransfer.P004.m1467), (EN.Certificate.SharedKeys.v18045, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18045, EN.Certificate.DegreeTransfer.P004.m1511), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1471), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v16279, EN.Certificate.DegreeTransfer.P004.m1512), (EN.Certificate.SharedKeys.v16463, EN.Certificate.DegreeTransfer.P004.m1475), (EN.Certificate.SharedKeys.v18049, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18049, EN.Certificate.DegreeTransfer.P004.m1513), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1479), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v17675, EN.Certificate.DegreeTransfer.P004.m1514), (EN.Certificate.SharedKeys.v17763, EN.Certificate.DegreeTransfer.P004.m1483), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1515), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1487), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_121_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨121, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03882 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (160069745409352880784913380527474165) 6072066657502822484839632301002326016, #[(⟨6, 121, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 121, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2417, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6825, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03885, EN.Certificate.DegreeTransfer.P004.m1516), (EN.Certificate.SharedKeys.v16219, EN.Certificate.DegreeTransfer.P004.m1491), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1460), (EN.Certificate.SharedKeys.v16403, EN.Certificate.DegreeTransfer.P004.m1492), (EN.Certificate.SharedKeys.v16450, EN.Certificate.DegreeTransfer.P004.m1461), (EN.Certificate.SharedKeys.v17657, EN.Certificate.DegreeTransfer.P004.m1493), (EN.Certificate.SharedKeys.v17672, EN.Certificate.DegreeTransfer.P004.m1464), (EN.Certificate.SharedKeys.v17737, EN.Certificate.DegreeTransfer.P004.m1494), (EN.Certificate.SharedKeys.v17757, EN.Certificate.DegreeTransfer.P004.m1465), (EN.Certificate.SharedKeys.v17979, EN.Certificate.DegreeTransfer.P004.m1495), (EN.Certificate.SharedKeys.v18034, EN.Certificate.DegreeTransfer.P004.m1468), (EN.Certificate.SharedKeys.v18045, EN.Certificate.DegreeTransfer.P004.m1496), (EN.Certificate.SharedKeys.v18419, EN.Certificate.DegreeTransfer.P004.m1469), (EN.Certificate.SharedKeys.v18968, EN.Certificate.DegreeTransfer.P004.m1497), (EN.Certificate.SharedKeys.v18999, EN.Certificate.DegreeTransfer.P004.m1472), (EN.Certificate.SharedKeys.v19442, EN.Certificate.DegreeTransfer.P004.m1498), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P004.m1473), (EN.Certificate.SharedKeys.v17985, EN.Certificate.DegreeTransfer.P004.m1499), (EN.Certificate.SharedKeys.v18040, EN.Certificate.DegreeTransfer.P004.m1476), (EN.Certificate.SharedKeys.v18049, EN.Certificate.DegreeTransfer.P004.m1500), (EN.Certificate.SharedKeys.v18425, EN.Certificate.DegreeTransfer.P004.m1477), (EN.Certificate.SharedKeys.v18973, EN.Certificate.DegreeTransfer.P004.m1501), (EN.Certificate.SharedKeys.v19004, EN.Certificate.DegreeTransfer.P004.m1480), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1502), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P004.m1481), (EN.Certificate.SharedKeys.v18984, EN.Certificate.DegreeTransfer.P004.m1503), (EN.Certificate.SharedKeys.v19464, EN.Certificate.DegreeTransfer.P004.m1484), (EN.Certificate.SharedKeys.v19015, EN.Certificate.DegreeTransfer.P004.m1504), (EN.Certificate.SharedKeys.v19503, EN.Certificate.DegreeTransfer.P004.m1485), (EN.Certificate.SharedKeys.v19949, EN.Certificate.DegreeTransfer.P004.m1505), (EN.Certificate.SharedKeys.v19974, EN.Certificate.DegreeTransfer.P004.m1488), (EN.Certificate.SharedKeys.v19977, EN.Certificate.DegreeTransfer.P004.m1506), (EN.Certificate.SharedKeys.v19995, EN.Certificate.DegreeTransfer.P004.m1489)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_121_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01840
end
