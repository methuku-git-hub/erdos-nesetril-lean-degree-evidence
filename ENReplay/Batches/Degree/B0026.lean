module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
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
public import EN.Certificate.ReplayCompactTargets

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (19167) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03835, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16191, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17483, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17502, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17568, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17599, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17605, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17623, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17640, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03834 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (19167) 67108864, #[(⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03835, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16191, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16376, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16648, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16815, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16840, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17166, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17205, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17173, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17212, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17391, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17425, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17483, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17502, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17568, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17599, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17574, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17605, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17623, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17640, EN.Certificate.DegreeTransfer.P004.m1413)]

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00110 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-220923) 33554432, #[(⟨3, 7, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[4, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00112, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00327, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00574, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00574, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00716, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00110 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (24773) 8388608, #[(⟨3, 7, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00111, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00382, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00574, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00643, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00716, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[3, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00110 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (24773) 8388608, #[(⟨3, 7, 0, 1, #[3, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[3, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00111, EN.Certificate.DegreeTransfer.P001.m0569), (EN.Certificate.SharedKeys.v00382, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00574, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00643, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00716, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1910473) 33554432, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00327, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00903, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01482, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01482, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02307, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02460, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03371, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1568891) 67108864, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00326, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01140, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01482, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02064, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02307, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02606, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03125, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03371, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1568891) 67108864, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00326, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01140, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01482, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02064, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02307, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02606, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03125, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03371, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00324 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2434807) 33554432, #[(⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00325, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01985, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02460, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02606, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02606, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02860, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03125, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03371, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (274209) 67108864, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00903, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03842, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04137, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04137, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04651, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04867, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04867, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07335, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08167, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-883063) 67108864, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00902, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v03978, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04137, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04570, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04651, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06667, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06667, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07722, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08077, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08167, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-883063) 67108864, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00902, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v03978, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04137, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04570, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04651, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06667, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06667, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07722, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08077, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08167, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-253787) 33554432, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00901, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04794, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04867, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06667, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07225, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07335, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07722, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07722, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08077, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08167, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00900 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-253787) 33554432, #[(⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00901, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04794, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04867, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05510, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05711, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06667, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06867, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07225, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07335, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07722, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07722, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07922, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08077, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08167, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-376499) 67108864, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03842, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15949, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16002, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16002, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16167, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16205, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16205, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16205, EN.Certificate.DegreeTransfer.P004.m1398), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1445), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17503, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17641, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (630527) 67108864, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03841, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15976, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16002, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16153, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16167, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17624, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17641, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (630527) 67108864, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03841, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15976, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16002, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16153, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16167, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17624, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17641, EN.Certificate.DegreeTransfer.P004.m1413)]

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
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-109705) 16777216, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03840, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16192, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16205, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16816, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16816, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17484, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17503, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17624, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17641, EN.Certificate.DegreeTransfer.P004.m1413)]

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
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-109705) 16777216, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03840, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16192, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16205, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16816, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16816, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17484, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17503, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17624, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17641, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03839 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-109705) 16777216, #[(⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2943, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3070, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03840, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16192, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16205, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16349, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16379, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16617, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16649, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16816, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16816, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16841, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17167, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17206, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17392, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17426, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17484, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17503, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17569, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17600, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17624, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17641, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6903633) 67108864, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00362, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00924, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01498, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02323, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02448, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02957, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2438867) 33554432, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00361, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01161, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01498, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02085, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02323, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02585, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6113045) 67108864, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00360, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01203, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01577, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02085, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02323, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02661, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02957, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00358 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1097647) 16777216, #[(⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00359, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01878, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02448, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02585, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02839, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02661, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02957, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03392, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-231373) 33554432, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00924, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03848, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04143, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04657, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04862, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05751, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04873, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07342, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (702947) 67108864, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00923, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03985, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04143, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04577, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04657, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05503, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05517, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06681, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07729, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1073611) 67108864, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00922, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04010, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04167, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04577, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04657, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05552, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05751, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06681, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07761, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-893871) 33554432, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00921, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04763, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04862, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05503, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05704, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05552, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05751, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06874, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07232, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07342, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07729, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07761, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00919 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-375693) 67108864, #[(⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00920, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04801, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04873, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05517, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05718, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05758, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06681, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06881, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07232, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07342, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07729, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07929, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07761, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07961, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08084, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08174, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (729625) 67108864, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03848, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15950, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16003, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16168, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16204, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16385, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1398), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1400), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16843, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17504, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17601, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17642, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (689711) 33554432, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03847, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15977, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16003, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16154, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16168, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16348, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17169, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17570, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17601, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17625, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17642, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-515199) 16777216, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03846, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15981, EN.Certificate.DegreeTransfer.P004.m1430), (EN.Certificate.SharedKeys.v16007, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16154, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16168, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16355, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16385, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1434), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1400), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17625, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17642, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_63_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (642587) 33554432, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03845, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v16187, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16204, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16348, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16378, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16355, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16385, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16618, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16650, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16817, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16817, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17485, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17504, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17570, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17601, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17625, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17642, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5783) 16777216, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03844, EN.Certificate.DegreeTransfer.P004.m1448), (EN.Certificate.SharedKeys.v16193, EN.Certificate.DegreeTransfer.P004.m1449), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16817, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16818, EN.Certificate.DegreeTransfer.P004.m1450), (EN.Certificate.SharedKeys.v16843, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17169, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17485, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17504, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17570, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17601, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17625, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17642, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03843 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (5783) 16777216, #[(⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3902, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03844, EN.Certificate.DegreeTransfer.P004.m1448), (EN.Certificate.SharedKeys.v16193, EN.Certificate.DegreeTransfer.P004.m1449), (EN.Certificate.SharedKeys.v16206, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16350, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16380, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16361, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16386, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16619, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16651, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16817, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16842, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17168, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17207, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17174, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17213, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17393, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17427, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16818, EN.Certificate.DegreeTransfer.P004.m1450), (EN.Certificate.SharedKeys.v16843, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17169, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17208, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17175, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17214, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17394, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17428, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17485, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17504, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17570, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17601, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17575, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17606, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17625, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17642, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_63_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00094 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1145393) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 4]⟩, -1), (⟨4, 15, 0, 3, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00095, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00397, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00559, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00653, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00702, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00094 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-818429) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 3]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00103, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00313, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00549, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00559, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00702, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00094 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1681719) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 3]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 3]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 3, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00098, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00372, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00549, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00653, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00702, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-259541) 67108864, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00397, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00940, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01519, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01598, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02344, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02476, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02902, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03020, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03463, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1052003) 67108864, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00396, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01134, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01519, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02106, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02344, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02600, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02902, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03217, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03463, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (481205) 67108864, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00395, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01215, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01598, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02106, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02344, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02749, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03020, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03217, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03463, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00393 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-65517) 8388608, #[(⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00394, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02005, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02476, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02600, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02902, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02749, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03020, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03217, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03463, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-495877) 67108864, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00940, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03853, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04149, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04173, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04663, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04879, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04879, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07355, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07948, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07980, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08196, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (218615) 16777216, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00939, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03991, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04149, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04583, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04663, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05531, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06709, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05531, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06709, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07748, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07948, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08106, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08196, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-275481) 33554432, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00938, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04016, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04173, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04583, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04663, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05608, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06709, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05608, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06709, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07780, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07980, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08106, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08196, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-547279) 67108864, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00937, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04815, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04879, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05531, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05608, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06709, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07245, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07355, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07748, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07948, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07780, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07980, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08106, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08196, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00936 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-547279) 67108864, #[(⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00937, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04815, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04879, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05531, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05732, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05608, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05779, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06709, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06909, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07245, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07355, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07748, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07948, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07780, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07980, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08106, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08196, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-365655) 67108864, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03853, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15951, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16004, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16008, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16169, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16207, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16207, EN.Certificate.DegreeTransfer.P004.m1390), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16845, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16207, EN.Certificate.DegreeTransfer.P004.m1398), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1400), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16845, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16845, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17506, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17604, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17609, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17646, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (40395) 33554432, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03852, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15978, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16004, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16155, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16169, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16352, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16352, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17172, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16352, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17172, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17172, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17573, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17604, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17629, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17646, EN.Certificate.DegreeTransfer.P004.m1413)]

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
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (113995) 67108864, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03851, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15982, EN.Certificate.DegreeTransfer.P004.m1430), (EN.Certificate.SharedKeys.v16008, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16155, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16169, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16363, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16363, EN.Certificate.DegreeTransfer.P004.m1432), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1392), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17178, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16363, EN.Certificate.DegreeTransfer.P004.m1434), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1400), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17178, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17178, EN.Certificate.DegreeTransfer.P004.m1436), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17578, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17609, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17629, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17646, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_63_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03849 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (31925) 16777216, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03850, EN.Certificate.DegreeTransfer.P004.m1438), (EN.Certificate.SharedKeys.v16195, EN.Certificate.DegreeTransfer.P004.m1439), (EN.Certificate.SharedKeys.v16207, EN.Certificate.DegreeTransfer.P004.m1386), (EN.Certificate.SharedKeys.v16352, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16382, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16363, EN.Certificate.DegreeTransfer.P004.m1431), (EN.Certificate.SharedKeys.v16389, EN.Certificate.DegreeTransfer.P004.m1388), (EN.Certificate.SharedKeys.v16623, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16655, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16820, EN.Certificate.DegreeTransfer.P004.m1440), (EN.Certificate.SharedKeys.v16845, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17172, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17178, EN.Certificate.DegreeTransfer.P004.m1433), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16820, EN.Certificate.DegreeTransfer.P004.m1441), (EN.Certificate.SharedKeys.v16845, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17172, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17211, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17178, EN.Certificate.DegreeTransfer.P004.m1435), (EN.Certificate.SharedKeys.v17217, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17398, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17432, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17487, EN.Certificate.DegreeTransfer.P004.m1442), (EN.Certificate.SharedKeys.v17506, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17573, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17604, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17578, EN.Certificate.DegreeTransfer.P004.m1437), (EN.Certificate.SharedKeys.v17609, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17629, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17646, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_63_3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (31925) 16777216, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (31925) 16777216, #[(⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3902, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00418 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-760807) 33554432, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00421, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00956, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02371, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02435, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03479, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00418 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72755) 67108864, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00420, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01258, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01635, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02164, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02371, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03233, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03479, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-72755) 67108864, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00418 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1264665) 67108864, #[(⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[2, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00419, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01842, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02435, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02944, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03233, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03479, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1268643) 67108864, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00956, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04673, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04857, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06915, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04889, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07361, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (13553) 8388608, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00955, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04029, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04185, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04601, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04673, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06715, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06915, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (13553) 8388608, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-475291) 67108864, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00954, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04756, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04857, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05746, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06715, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06915, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07251, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07361, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00952 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1353449) 67108864, #[(⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00953, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04821, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04889, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05784, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06746, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06946, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07251, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07361, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07987, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08112, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08202, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1109961) 33554432, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3903, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03858, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v15952, EN.Certificate.DegreeTransfer.P004.m1382), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P004.m1384), (EN.Certificate.SharedKeys.v16171, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16203, EN.Certificate.DegreeTransfer.P004.m1447), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1443), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16209, EN.Certificate.DegreeTransfer.P004.m1451), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1444), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P004.m1394), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1396), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16209, EN.Certificate.DegreeTransfer.P004.m1452), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1445), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v16846, EN.Certificate.DegreeTransfer.P004.m1402), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1404), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v16852, EN.Certificate.DegreeTransfer.P004.m1406), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P004.m1408), (EN.Certificate.SharedKeys.v17440, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17507, EN.Certificate.DegreeTransfer.P004.m1410), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1412), (EN.Certificate.SharedKeys.v17647, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_63_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨63, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03854 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (143707) 8388608, #[(⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 255, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2431, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2558, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2943, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3070, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3071, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3070, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 4095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03857, EN.Certificate.DegreeTransfer.P004.m1446), (EN.Certificate.SharedKeys.v15984, EN.Certificate.DegreeTransfer.P004.m1414), (EN.Certificate.SharedKeys.v16010, EN.Certificate.DegreeTransfer.P004.m1383), (EN.Certificate.SharedKeys.v16158, EN.Certificate.DegreeTransfer.P004.m1415), (EN.Certificate.SharedKeys.v16171, EN.Certificate.DegreeTransfer.P004.m1385), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P004.m1416), (EN.Certificate.SharedKeys.v16384, EN.Certificate.DegreeTransfer.P004.m1387), (EN.Certificate.SharedKeys.v16624, EN.Certificate.DegreeTransfer.P004.m1417), (EN.Certificate.SharedKeys.v16656, EN.Certificate.DegreeTransfer.P004.m1389), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1418), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1391), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P004.m1419), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1393), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1420), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1395), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1421), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1397), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1422), (EN.Certificate.SharedKeys.v16390, EN.Certificate.DegreeTransfer.P004.m1399), (EN.Certificate.SharedKeys.v16629, EN.Certificate.DegreeTransfer.P004.m1423), (EN.Certificate.SharedKeys.v16661, EN.Certificate.DegreeTransfer.P004.m1401), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P004.m1424), (EN.Certificate.SharedKeys.v17218, EN.Certificate.DegreeTransfer.P004.m1403), (EN.Certificate.SharedKeys.v17399, EN.Certificate.DegreeTransfer.P004.m1425), (EN.Certificate.SharedKeys.v17433, EN.Certificate.DegreeTransfer.P004.m1405), (EN.Certificate.SharedKeys.v17186, EN.Certificate.DegreeTransfer.P004.m1426), (EN.Certificate.SharedKeys.v17225, EN.Certificate.DegreeTransfer.P004.m1407), (EN.Certificate.SharedKeys.v17406, EN.Certificate.DegreeTransfer.P004.m1427), (EN.Certificate.SharedKeys.v17440, EN.Certificate.DegreeTransfer.P004.m1409), (EN.Certificate.SharedKeys.v17579, EN.Certificate.DegreeTransfer.P004.m1428), (EN.Certificate.SharedKeys.v17610, EN.Certificate.DegreeTransfer.P004.m1411), (EN.Certificate.SharedKeys.v17630, EN.Certificate.DegreeTransfer.P004.m1429), (EN.Certificate.SharedKeys.v17647, EN.Certificate.DegreeTransfer.P004.m1413)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_63_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01712
end
