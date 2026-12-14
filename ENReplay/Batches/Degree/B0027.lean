module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import ENReplay.Keys.P000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (143707) 8388608, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03857, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15984, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16158, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16171, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16624, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17440, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17630, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17647, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-697983) 33554432, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2359, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03856, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v16186, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16624, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16821, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16821, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17488, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17507, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17630, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17647, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (36847) 16777216, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03855, EN.Certificate.DegreeTransfer.P004.m1448), (EN.Certificate.SharedKeys.v16196, EN.Certificate.DegreeTransfer.P004.m1449), (EN.Certificate.SharedKeys.v16209, EN.Certificate.DegreeTransfer.P004.m1451), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16821, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16827, EN.Certificate.DegreeTransfer.P004.m1450), (EN.Certificate.SharedKeys.v16852, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17440, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17488, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17507, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17630, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17647, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (36847) 16777216, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00965 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-590693) 67108864, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00968, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03863, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04677, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04873, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04873, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07366, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08207, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00965 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (7667) 8388608, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00967, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04035, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04190, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04606, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04677, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06721, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06721, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08117, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08207, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (7667) 8388608, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00965 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-69241) 33554432, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00966, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04769, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04873, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05559, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06721, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06921, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07256, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07366, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07993, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08117, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08207, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-69241) 33554432, #[(⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-974387) 33554432, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03863, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15953, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16172, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1451), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16847, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17434, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16210, EN.Certificate.DegreeTransfer.P004.m1452), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P004.m1445), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17508, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17648, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (829371) 67108864, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03862, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15985, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16011, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16159, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16172, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16625, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16625, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17400, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17434, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17631, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17648, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (829371) 67108864, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (551735) 33554432, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03861, EN.Certificate.DegreeTransfer.P004.m1453), (EN.Certificate.SharedKeys.v16188, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16356, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16625, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16657, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16822, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16847, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17180, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17219, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17400, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17434, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16823, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17489, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17508, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17631, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17648, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (551735) 33554432, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2359, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03859 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1617741) 67108864, #[(⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03860, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v16197, EN.Certificate.DegreeTransfer.P004.m1454), (EN.Certificate.SharedKeys.v16210, EN.Certificate.DegreeTransfer.P004.m1452), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16366, EN.Certificate.DegreeTransfer.P004.m1434), (EN.Certificate.SharedKeys.v16391, EN.Certificate.DegreeTransfer.P004.m1445), (EN.Certificate.SharedKeys.v16630, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16662, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16823, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16823, EN.Certificate.DegreeTransfer.P004.m1450), (EN.Certificate.SharedKeys.v16848, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17181, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17220, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17401, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17435, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17489, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17508, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17580, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17611, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17631, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17648, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.DegreeTransfer.Extensions.x4_63_5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00442 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4386139) 67108864, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00445, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00984, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01656, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01656, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02387, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02492, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02999, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02999, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03507, EN.Certificate.DegreeTransfer.P001.m0530)]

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

end EN.Certificate.ReplayDegreeRows.Rows01728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00442 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1325433) 67108864, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00444, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01231, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01656, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02180, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02387, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02695, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02999, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03261, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03507, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def row1 : WeightedRow := ⟨mkRat (1325433) 67108864, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00442 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (230937) 16777216, #[(⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00443, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01895, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02492, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02695, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02999, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02695, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02999, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03261, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03507, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1242555) 67108864, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00984, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03868, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04197, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04197, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04683, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04885, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05772, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05772, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06940, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04894, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06965, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07384, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08222, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (63651) 33554432, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00983, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04042, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04197, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04612, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04683, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05573, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05772, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06740, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06940, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05636, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06765, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06965, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07821, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08132, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08222, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (63651) 33554432, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1384875) 67108864, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00982, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04781, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04885, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05573, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05772, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05573, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05772, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06740, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06940, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07274, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07384, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07821, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07821, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08132, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08222, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00980 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-164203) 33554432, #[(⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00981, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04833, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04894, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05636, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05636, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05796, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06765, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06965, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07274, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07384, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07821, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07821, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08021, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08132, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08222, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-533449) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03868, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15954, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16012, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16012, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16173, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16208, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16388, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16388, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16660, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16211, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16665, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16851, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16211, EN.Certificate.DegreeTransfer.P004.m1398), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1445), (EN.Certificate.SharedKeys.v16665, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16851, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16854, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17228, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17228, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17443, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17511, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17651, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (11681) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03867, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15986, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16012, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16160, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16173, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16358, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16388, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16628, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16660, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16368, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16633, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16665, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17405, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16368, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16633, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16665, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17405, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17189, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17228, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17409, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17443, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17584, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17634, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17651, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (11681) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (129071) 67108864, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2359, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03866, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v16190, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16208, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16358, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16388, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16358, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16388, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16628, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16660, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16826, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16851, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17405, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16826, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16851, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17405, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17492, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17511, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17584, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17584, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17634, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17651, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03864 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (81887) 16777216, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03865, EN.Certificate.DegreeTransfer.P004.m1448), (EN.Certificate.SharedKeys.v16199, EN.Certificate.DegreeTransfer.P004.m1449), (EN.Certificate.SharedKeys.v16211, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16368, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16368, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16393, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16633, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16665, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16826, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16851, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17185, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17224, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17405, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17439, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16829, EN.Certificate.DegreeTransfer.P004.m1450), (EN.Certificate.SharedKeys.v16854, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17189, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17228, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17189, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17228, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17409, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17443, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17492, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17511, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17584, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17584, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17615, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17634, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17651, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (81887) 16777216, #[(⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00072 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-312827) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 4]⟩, -1), (⟨4, 15, 3, 3, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00073, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00469, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00594, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00594, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00680, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00072 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (136151) 67108864, #[(⟨3, 7, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00077, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00278, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00527, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00594, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00680, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00072 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (136151) 67108864, #[(⟨3, 7, 0, 0, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00077, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00278, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00527, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00594, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00680, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00466 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-75691) 16777216, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00469, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00996, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01677, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01677, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02403, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02504, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03518, EN.Certificate.DegreeTransfer.P001.m0605)]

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00466 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (63101) 33554432, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00468, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01176, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01677, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02217, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02403, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02731, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03272, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03518, EN.Certificate.DegreeTransfer.P001.m0605)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (63101) 33554432, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00466 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-296561) 16777216, #[(⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00467, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02022, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02504, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02731, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02731, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03075, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03272, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03518, EN.Certificate.DegreeTransfer.P001.m0605)]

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
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00993 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1117553) 33554432, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00996, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03872, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04203, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04203, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04688, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04899, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v07010, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04899, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v07010, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07406, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v08066, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08066, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08226, EN.Certificate.DegreeTransfer.P004.m1455)]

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
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00993 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (7447) 33554432, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00995, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04055, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04203, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04624, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04688, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05671, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06810, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07010, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05671, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06810, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v07010, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07866, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08066, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08136, EN.Certificate.DegreeTransfer.P004.m1456), (EN.Certificate.SharedKeys.v08226, EN.Certificate.DegreeTransfer.P004.m1455)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (7447) 33554432, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00993 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-167589) 67108864, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00994, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04851, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04899, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05671, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05671, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05815, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06810, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07010, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07296, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07406, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07866, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08066, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07866, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08066, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08136, EN.Certificate.DegreeTransfer.P004.m1456), (EN.Certificate.SharedKeys.v08226, EN.Certificate.DegreeTransfer.P004.m1455)]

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-167589) 67108864, #[(⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03869 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-745275) 67108864, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03872, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15955, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16013, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16013, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16174, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16212, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16212, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16858, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16212, EN.Certificate.DegreeTransfer.P004.m1398), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1445), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16858, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16858, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17515, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17652, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03869 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8889) 16777216, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03871, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15988, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16013, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16162, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16174, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16640, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16640, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17417, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16640, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17417, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17417, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17635, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17652, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-8889) 16777216, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03869 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4669) 8388608, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03870, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16202, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16212, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16396, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16640, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16672, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16833, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16858, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17417, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16833, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16858, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17196, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17235, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17417, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17451, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17496, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17515, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17591, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17622, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17635, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17652, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-4669) 8388608, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-4669) 8388608, #[(⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows01760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[2, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00010 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4495969) 67108864, #[(⟨2, 1, 0, 0, #[2, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[2, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00011, EN.Certificate.DegreeTransfer.P001.m0441), (EN.Certificate.SharedKeys.v00042, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00090, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4495969) 67108864, #[(⟨2, 1, 0, 0, #[2, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[2, 2, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00034 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1436641) 16777216, #[(⟨3, 3, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 3, 0]⟩, -1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00036, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00179, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00298, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00488, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00600, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00034 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1001271) 67108864, #[(⟨3, 3, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 2, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00042, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00132, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00298, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00413, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00600, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00034 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-11261011) 67108864, #[(⟨3, 3, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00035, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00237, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00413, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00488, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00600, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00123 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2034417) 33554432, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00125, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00759, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00886, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01281, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01281, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01700, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01781, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00123 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-363203) 8388608, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00132, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00732, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00886, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00946, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00946, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01622, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01781, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00123 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (122233) 8388608, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00124, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00807, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00946, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01281, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01374, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01622, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01700, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01781, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (122233) 8388608, #[(⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3362991) 67108864, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00179, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00763, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01119, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01846, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02637, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03029, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3362991) 67108864, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00179, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00763, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01119, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01846, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02637, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03029, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-938783) 33554432, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00178, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01015, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01846, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02525, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02637, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02637, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03029, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00177 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-938783) 33554432, #[(⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00178, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v01015, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01846, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02525, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02637, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02637, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03029, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (616447) 33554432, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00759, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03875, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v03971, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04495, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04564, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06211, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06211, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07410, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07500, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07825, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08025, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1616183) 33554432, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00763, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03798, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03971, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04564, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04755, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05542, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04755, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05542, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07132, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07500, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07650, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08025, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00756 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-375307) 16777216, #[(⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00757, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04699, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04755, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05412, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05542, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06211, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06463, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07014, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07132, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07410, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07500, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07566, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07650, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07825, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08025, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01776
end
