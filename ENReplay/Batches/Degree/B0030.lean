module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00753 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-361197) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00754, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04696, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04753, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04991, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05215, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05413, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05543, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06210, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06462, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07013, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07131, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07409, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07499, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07567, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07651, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07824, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08024, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-361197) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03897 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5696931) 67108864, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03902, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15964, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16032, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16282, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16466, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16729, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18127, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16729, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18127, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19400, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19462, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20018, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20092, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20121, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20264, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20351, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03897 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-558739) 67108864, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03901, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16015, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16032, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16415, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16466, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16510, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17767, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16903, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18431, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16903, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18431, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18982, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19462, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20053, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20092, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20155, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20351, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03897 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1358351) 33554432, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03900, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16214, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16282, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16415, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16466, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17653, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17767, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18055, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18127, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18431, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18055, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18127, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18431, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19998, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20018, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20053, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20092, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20225, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20264, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20351, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03897 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6457381) 67108864, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03899, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16244, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16510, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17653, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17767, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18200, EN.Certificate.DegreeTransfer.P004.m1589), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18200, EN.Certificate.DegreeTransfer.P004.m1590), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20103, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20121, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20155, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20225, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20264, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20351, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03897 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-287661) 33554432, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03898, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16679, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16729, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16903, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16948, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18055, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18127, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18431, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18521, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18200, EN.Certificate.DegreeTransfer.P004.m1589), (EN.Certificate.SharedKeys.v18224, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18612, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18642, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19017, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19062, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19505, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19560, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18934, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19400, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18982, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19462, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v19998, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20018, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20053, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20092, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20103, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20121, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20155, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20194, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20225, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20264, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20303, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20351, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-287661) 33554432, #[(⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3270317) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00063, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00153, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00349, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00354, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00624, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1245289) 67108864, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00058, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00206, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00354, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00503, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00624, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00057 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3669041) 33554432, #[(⟨3, 3, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00060, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00201, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00349, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00503, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00624, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-842675) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00212, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00783, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01158, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01328, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02082, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01875, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02118, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02659, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03046, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00203 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3861909) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 58, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00205, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01037, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01328, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01861, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02082, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02537, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02659, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02700, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03046, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3553123) 67108864, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00208, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00794, EN.Certificate.DegreeTransfer.P002.m0641), (EN.Certificate.SharedKeys.v01158, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01861, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02082, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01337, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02118, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02700, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03046, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4237319) 33554432, #[(⟨4, 13, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00204, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01044, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01875, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01337, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02118, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02537, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02659, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02700, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03046, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01033 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (65217) 1048576, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01038, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03909, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04228, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05086, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05840, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06042, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06373, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08628, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08898, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09547, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01033 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1003025) 33554432, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01037, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03959, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04228, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05183, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05840, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05979, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08549, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05476, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06373, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08327, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08898, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09610, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01033 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2119411) 33554432, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01036, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04718, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05086, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05183, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05840, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07034, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08549, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07052, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08628, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08327, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08898, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09787, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01033 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6898075) 33554432, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01035, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04949, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05979, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07034, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08549, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09500, EN.Certificate.DegreeTransfer.P002.m0643), (EN.Certificate.SharedKeys.v09547, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09610, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09787, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01033 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3691301) 67108864, #[(⟨5, 58, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01034, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04964, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06042, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05476, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06373, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07052, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08628, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08327, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08898, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09500, EN.Certificate.DegreeTransfer.P002.m0643), (EN.Certificate.SharedKeys.v09547, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09610, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09787, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09993, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10041, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10190, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00141 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (12871523) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00153, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00741, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00907, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00914, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01544, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00958, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01558, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01563, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00141 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (8593921) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00144, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00775, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00914, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01296, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01544, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01315, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01563, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00141 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (678575) 8388608, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00147, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00768, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00907, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01296, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01544, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01310, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01558, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00141 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (277399) 67108864, #[(⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 7, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00142, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00824, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00958, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01310, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01558, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01315, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01563, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01713, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01794, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00771 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5098475) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00783, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03803, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03982, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04084, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04574, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04759, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05229, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05550, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06469, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04766, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05236, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05557, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06476, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07138, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07506, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07658, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08031, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00771 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (4981461) 67108864, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00774, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03908, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04084, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04500, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04574, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05419, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05550, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06217, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06469, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05425, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05557, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06224, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06476, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07574, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07658, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07831, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08031, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00771 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (370819) 16777216, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00778, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03879, EN.Certificate.DegreeTransfer.P004.m1595), (EN.Certificate.SharedKeys.v03982, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04500, EN.Certificate.DegreeTransfer.P004.m1530), (EN.Certificate.SharedKeys.v04574, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04996, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05229, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06217, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06469, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05003, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05236, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06224, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06476, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07416, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07506, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07831, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08031, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00771 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-327) 524288, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00773, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04703, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04759, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04996, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05229, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05419, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05550, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06217, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06469, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07020, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07138, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07416, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07506, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07574, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07658, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07831, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08031, EN.Certificate.DegreeTransfer.P001.m0500)]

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00771 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-175435) 16777216, #[(⟨5, 29, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00772, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04708, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04766, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05003, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05236, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05425, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05557, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06224, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06476, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07020, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07138, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07416, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07506, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07574, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07658, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07831, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08031, EN.Certificate.DegreeTransfer.P001.m0500)]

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
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03903 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3083585) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03909, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15965, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16034, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16284, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16468, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16724, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16942, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18128, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18522, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18225, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16730, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16949, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18129, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18523, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18226, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19064, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19397, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19459, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20019, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20093, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20122, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20265, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20352, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03903 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2099371) 67108864, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03908, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16016, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16034, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16416, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16468, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16511, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17768, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16897, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16942, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18432, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18522, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18613, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16904, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16949, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18433, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18523, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18979, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19459, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20054, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20093, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20352, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03903 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (3649469) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03907, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16215, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16284, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16416, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16468, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17654, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17768, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18056, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18128, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18432, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18522, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19018, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18057, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18129, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18433, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18523, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19019, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19064, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19999, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20019, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20054, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20093, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20265, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20352, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03903 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1045069) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03906, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16245, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16335, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16511, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16558, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17654, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17681, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17768, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17795, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18201, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18225, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18613, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19018, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18202, EN.Certificate.DegreeTransfer.P004.m1590), (EN.Certificate.SharedKeys.v18226, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19019, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19064, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20104, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20122, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20265, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20352, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03903 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2250563) 67108864, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2858, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03905, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16674, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16724, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16897, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16942, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18056, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18128, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18432, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18522, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18201, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18225, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18613, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18643, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19018, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19063, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19506, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19561, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18931, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19397, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18979, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19459, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v19999, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20019, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20054, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20093, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20104, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20122, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20265, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20352, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03903 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (283177) 33554432, #[(⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03904, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16680, EN.Certificate.DegreeTransfer.P004.m1598), (EN.Certificate.SharedKeys.v16730, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16904, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16949, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18057, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18129, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18433, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18523, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18202, EN.Certificate.DegreeTransfer.P004.m1590), (EN.Certificate.SharedKeys.v18226, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18614, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18644, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19019, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19064, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19507, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19562, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18931, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19397, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18979, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19459, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v19999, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20019, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20054, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20093, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20104, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20122, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20156, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20195, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20226, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20265, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20304, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20352, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_122_5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00053 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (971) 33554432, #[(⟨3, 3, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 13, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00054, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00197, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00345, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00494, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00615, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00053 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2152965) 67108864, #[(⟨3, 3, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 1, #[0, 2, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 1, 2]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00055, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00192, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00340, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00494, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00615, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00053 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-4572755) 67108864, #[(⟨3, 3, 0, 1, #[0, 1, 2]⟩, 1), (⟨3, 3, 0, 1, #[1, 1, 2]⟩, -1), (⟨4, 7, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 1, 2]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00061, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00149, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00340, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00345, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00615, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00182 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-708977) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00183, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01050, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01873, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01344, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02112, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02528, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02643, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02705, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03036, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00182 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1410159) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00192, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00792, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01143, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01850, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02067, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01344, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02112, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02705, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03036, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00182 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1628167) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00202, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00770, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01143, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01311, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02067, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01873, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02112, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02643, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03036, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00182 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1884007) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00186, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01020, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01311, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01850, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02067, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02528, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02643, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02705, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03036, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00191 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3474475) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00197, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00799, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01152, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01856, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02076, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01349, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02124, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02714, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03041, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00191 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2682297) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 58, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00192, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01051, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01882, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01349, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02124, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02529, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02645, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02714, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03041, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00191 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2000539) 67108864, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00207, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00777, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01152, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01316, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02076, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01882, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02124, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02645, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03041, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00191 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (4144105) 33554432, #[(⟨4, 13, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 2, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00194, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01025, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01316, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01856, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02076, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02529, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02645, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02714, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03041, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01046 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1137147) 33554432, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01050, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03915, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04233, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05093, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05845, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05991, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06289, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08561, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08751, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05448, EN.Certificate.DegreeTransfer.P004.m1599), (EN.Certificate.SharedKeys.v06290, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08259, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08753, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09573, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09723, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10000, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10195, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01046 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-458867) 16777216, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01051, EN.Certificate.DegreeTransfer.P002.m0645), (EN.Certificate.SharedKeys.v03914, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04233, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05092, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05845, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05446, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06289, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08255, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08751, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05992, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06290, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08562, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08753, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09571, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09723, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09999, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10195, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01046 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-231997) 33554432, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01049, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04704, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05092, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05093, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05845, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07019, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08255, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08561, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08751, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07021, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08562, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08259, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08753, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09766, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09999, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10000, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10195, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01046 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (796485) 67108864, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01047, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04967, EN.Certificate.DegreeTransfer.P001.m0639), (EN.Certificate.SharedKeys.v05992, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05448, EN.Certificate.DegreeTransfer.P004.m1599), (EN.Certificate.SharedKeys.v06290, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07021, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08562, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08259, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08753, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09497, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09571, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09573, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09723, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09766, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09999, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10000, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10195, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01046 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2234851) 33554432, #[(⟨5, 58, 1, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01048, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04965, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05446, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05991, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06289, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07019, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08255, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08561, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08751, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09497, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09571, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09573, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09723, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09766, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09999, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10000, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10195, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00790 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1322311) 33554432, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 61, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00799, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03808, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03994, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04090, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04586, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04772, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05250, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04772, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05250, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07151, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07524, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07675, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08037, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00790 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1351423) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00792, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03914, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04090, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04506, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04586, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05446, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06252, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05446, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06252, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07591, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07675, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07837, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08037, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00790 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1464645) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00795, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03878, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v03994, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04506, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04586, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05002, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05250, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06252, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05002, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05250, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06252, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07434, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07524, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07837, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08037, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00790 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1743197) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00791, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04715, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04772, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05002, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05250, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05446, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05578, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06252, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06504, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07033, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07151, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07434, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07524, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07591, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07675, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07837, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08037, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1743197) 67108864, #[(⟨5, 29, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03910 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1958753) 67108864, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03915, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15966, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16035, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16285, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16469, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16561, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17683, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17799, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16731, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18130, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18230, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16731, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18130, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18230, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19384, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19446, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20022, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20094, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20126, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20196, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20266, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20353, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03910 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (2431051) 67108864, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03914, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16017, EN.Certificate.DegreeTransfer.P004.m1564), (EN.Certificate.SharedKeys.v16035, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16417, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16469, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16513, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16561, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17770, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17799, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16905, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18435, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18619, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16905, EN.Certificate.DegreeTransfer.P004.m1572), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18435, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18619, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18971, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19446, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20055, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20094, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20157, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20196, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20305, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20353, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03910 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (623063) 8388608, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03913, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16216, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16285, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16417, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16469, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17655, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17683, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17770, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17799, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18058, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18130, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18435, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19023, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18058, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18130, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18435, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19023, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20002, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20022, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20055, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20094, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20227, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20266, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20305, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20353, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03910 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-56793) 16777216, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03912, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16248, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1536), (EN.Certificate.SharedKeys.v16513, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16561, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17655, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17683, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17770, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17799, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18206, EN.Certificate.DegreeTransfer.P004.m1589), (EN.Certificate.SharedKeys.v18230, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18619, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19023, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18206, EN.Certificate.DegreeTransfer.P004.m1590), (EN.Certificate.SharedKeys.v18230, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18619, EN.Certificate.DegreeTransfer.P004.m1574), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19023, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20108, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20126, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20157, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20196, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20227, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20266, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20305, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20353, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03910 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-264463) 16777216, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03911, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16681, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16731, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16905, EN.Certificate.DegreeTransfer.P004.m1568), (EN.Certificate.SharedKeys.v16951, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18058, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18130, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18435, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18525, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18206, EN.Certificate.DegreeTransfer.P004.m1589), (EN.Certificate.SharedKeys.v18230, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18619, EN.Certificate.DegreeTransfer.P004.m1570), (EN.Certificate.SharedKeys.v18649, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19023, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19068, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19512, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19567, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18923, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19384, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18971, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19446, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20002, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20022, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20055, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20094, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20108, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20126, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20157, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20196, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20227, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20266, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20305, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20353, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-264463) 16777216, #[(⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00252 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1628223) 33554432, #[(⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 3, #[0, 0, 0, 3]⟩, -1), (⟨5, 58, 1, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00253, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01072, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01926, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01402, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02186, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02550, EN.Certificate.DegreeTransfer.P001.m0476), (EN.Certificate.SharedKeys.v02753, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02760, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03078, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00252 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (804989) 16777216, #[(⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 13, 2, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00258, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00848, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01261, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01919, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02183, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01402, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02186, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02760, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03078, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01968
end
