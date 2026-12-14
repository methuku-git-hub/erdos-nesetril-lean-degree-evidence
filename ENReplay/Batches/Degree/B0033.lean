module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P004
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
public import EN.Certificate.ReplayMin.Minimum2
public import ENReplay.Keys.P000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P007
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P015
public import ENReplay.Keys.P036

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (205) 32768, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00052, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00181, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00329, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00490, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2445077) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 3, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00189, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01032, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01323, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01853, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02070, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02533, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02650, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02698, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03039, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1374811) 33554432, #[(⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00205, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00774, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01146, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01323, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02070, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01866, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02109, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02650, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03039, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2393887) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00195, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00788, EN.Certificate.DegreeTransfer.P002.m0641), (EN.Certificate.SharedKeys.v01146, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01853, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02070, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01332, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02109, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02698, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03039, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00187 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5493) 67108864, #[(⟨4, 13, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00188, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01041, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01866, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01332, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02109, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02533, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02650, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02698, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03039, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2706767) 33554432, #[(⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01032, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03960, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04227, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05184, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05839, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05978, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06268, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08548, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08723, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05477, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06374, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08331, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08900, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09611, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09717, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10042, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10189, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3966805) 33554432, #[(⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01037, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03908, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04227, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05085, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05839, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05425, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06268, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08241, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08723, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06043, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06374, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08629, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08900, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09545, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09717, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09992, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10189, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (168677) 33554432, #[(⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01031, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04717, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05085, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05184, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05839, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07032, EN.Certificate.DegreeTransfer.P005.m1607), (EN.Certificate.SharedKeys.v08241, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08548, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08723, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07054, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08629, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08331, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08900, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09786, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09992, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10042, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10189, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (66961) 4194304, #[(⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01029, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04966, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06043, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05477, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06374, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07054, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08629, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08331, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08900, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09499, EN.Certificate.DegreeTransfer.P005.m1611), (EN.Certificate.SharedKeys.v09545, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09611, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09717, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09786, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09992, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10042, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10189, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01028 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2618805) 67108864, #[(⟨5, 58, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01030, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04947, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05425, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05978, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06268, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07032, EN.Certificate.DegreeTransfer.P005.m1607), (EN.Certificate.SharedKeys.v08241, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08548, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08723, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09499, EN.Certificate.DegreeTransfer.P005.m1611), (EN.Certificate.SharedKeys.v09545, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09611, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09717, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09786, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09992, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10042, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10189, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (69023) 2097152, #[(⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03960, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15973, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16044, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16299, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16480, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16344, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16574, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17696, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17821, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16739, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18146, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18250, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16739, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18146, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18250, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19381, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20031, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20134, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2365565) 67108864, #[(⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03959, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16016, EN.Certificate.DegreeTransfer.P005.m1604), (EN.Certificate.SharedKeys.v16044, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16429, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16480, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16522, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16574, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17781, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17821, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16904, EN.Certificate.DegreeTransfer.P005.m1609), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18458, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18628, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16904, EN.Certificate.DegreeTransfer.P005.m1605), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18458, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18628, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18969, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20062, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20164, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (4457377) 67108864, #[(⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03958, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16226, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16299, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16429, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16480, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17663, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17696, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17781, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17821, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18074, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18146, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18458, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19051, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18074, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18146, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18458, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19051, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20011, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20031, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20062, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20234, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1296595) 33554432, #[(⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03957, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16256, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16344, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16522, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16574, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17663, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17696, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17781, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17821, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18211, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18250, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18628, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19051, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18211, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18250, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18628, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19051, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20116, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20134, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20164, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20234, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03955 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-197387) 16777216, #[(⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03956, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16689, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16739, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16904, EN.Certificate.DegreeTransfer.P005.m1609), (EN.Certificate.SharedKeys.v16964, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18074, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18146, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18458, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18548, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18211, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18250, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18628, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18676, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19051, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19096, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19548, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19603, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18921, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19381, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18969, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19443, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20011, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20031, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20062, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20116, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20134, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20164, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20234, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20273, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20312, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20360, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-197387) 16777216, #[(⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12503719) 67108864, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[0, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00002, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00027, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1160419) 8388608, #[(⟨2, 1, 0, 0, #[0, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 1]⟩, -1), (⟨3, 3, 0, 0, #[0, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00006, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00017, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00074, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-144333) 16777216, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00028, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00114, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00270, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00402, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-14699699) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00014, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00225, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00402, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00471, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1608243) 67108864, #[(⟨3, 3, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00162, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00270, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00471, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00576, EN.Certificate.DegreeTransfer.P001.m0447)]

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-378125) 4194304, #[(⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨5, 58, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00224, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01087, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01382, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01906, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02154, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02524, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02726, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02774, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03060, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-337335) 8388608, #[(⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00240, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00811, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01243, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01382, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02154, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01956, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02241, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02726, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03060, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3306701) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00230, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00862, EN.Certificate.DegreeTransfer.P002.m0641), (EN.Certificate.SharedKeys.v01243, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01906, EN.Certificate.DegreeTransfer.P002.m0640), (EN.Certificate.SharedKeys.v02154, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01411, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02241, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02774, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03060, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00222 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1137015) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00223, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01002, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01956, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01411, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02241, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02524, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02726, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02774, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03060, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-913009) 33554432, #[(⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 122, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01087, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03966, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04249, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05198, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05868, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v06003, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06303, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08574, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08765, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05470, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06367, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08336, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08907, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09606, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09736, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10049, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10208, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6638415) 67108864, #[(⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01092, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03927, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04249, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05148, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05868, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05452, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06303, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08276, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08765, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06030, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06367, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08649, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08907, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09578, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09736, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10013, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10208, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-64657) 1048576, #[(⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01086, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04743, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05148, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05198, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05868, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07092, EN.Certificate.DegreeTransfer.P005.m1607), (EN.Certificate.SharedKeys.v08276, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08574, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08765, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07075, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08649, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08336, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08907, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09794, EN.Certificate.DegreeTransfer.P005.m1600), (EN.Certificate.SharedKeys.v10013, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10049, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10208, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (498803) 33554432, #[(⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 692, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01084, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04941, EN.Certificate.DegreeTransfer.P002.m0644), (EN.Certificate.SharedKeys.v06030, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05470, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06367, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07075, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08649, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08336, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08907, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09495, EN.Certificate.DegreeTransfer.P002.m0648), (EN.Certificate.SharedKeys.v09578, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09606, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09736, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09794, EN.Certificate.DegreeTransfer.P005.m1600), (EN.Certificate.SharedKeys.v10013, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10049, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10208, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01083 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-86629) 8388608, #[(⟨5, 58, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 692, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01085, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04972, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05452, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06003, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06303, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07092, EN.Certificate.DegreeTransfer.P005.m1607), (EN.Certificate.SharedKeys.v08276, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08574, EN.Certificate.DegreeTransfer.P005.m1606), (EN.Certificate.SharedKeys.v08765, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09495, EN.Certificate.DegreeTransfer.P002.m0648), (EN.Certificate.SharedKeys.v09578, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09606, EN.Certificate.DegreeTransfer.P002.m0642), (EN.Certificate.SharedKeys.v09736, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09794, EN.Certificate.DegreeTransfer.P005.m1600), (EN.Certificate.SharedKeys.v10013, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10049, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10208, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-7281955) 67108864, #[(⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 250, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03966, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v15974, EN.Certificate.DegreeTransfer.P004.m1532), (EN.Certificate.SharedKeys.v16045, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16301, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16482, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16343, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16573, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17697, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17822, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16741, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18149, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18249, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16741, EN.Certificate.DegreeTransfer.P004.m1548), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18149, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18249, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v19386, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20032, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20133, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_122_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-465857) 67108864, #[(⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03965, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16019, EN.Certificate.DegreeTransfer.P005.m1604), (EN.Certificate.SharedKeys.v16045, EN.Certificate.DegreeTransfer.P004.m1533), (EN.Certificate.SharedKeys.v16434, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16482, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v16520, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16573, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17784, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17822, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v16908, EN.Certificate.DegreeTransfer.P005.m1609), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18461, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18627, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v16908, EN.Certificate.DegreeTransfer.P005.m1605), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P004.m1549), (EN.Certificate.SharedKeys.v18461, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v18627, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v18973, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20063, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20165, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20313, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_122_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-821509) 33554432, #[(⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2417, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7860, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03964, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16229, EN.Certificate.DegreeTransfer.P004.m1580), (EN.Certificate.SharedKeys.v16301, EN.Certificate.DegreeTransfer.P004.m1534), (EN.Certificate.SharedKeys.v16434, EN.Certificate.DegreeTransfer.P004.m1565), (EN.Certificate.SharedKeys.v16482, EN.Certificate.DegreeTransfer.P004.m1535), (EN.Certificate.SharedKeys.v17665, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17697, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17784, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17822, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18077, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18149, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18461, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v19052, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18077, EN.Certificate.DegreeTransfer.P004.m1584), (EN.Certificate.SharedKeys.v18149, EN.Certificate.DegreeTransfer.P004.m1550), (EN.Certificate.SharedKeys.v18461, EN.Certificate.DegreeTransfer.P004.m1573), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1551), (EN.Certificate.SharedKeys.v19052, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20012, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20032, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20063, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20235, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20313, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_122_2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2827485) 67108864, #[(⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2420, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6577, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03963, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v16254, EN.Certificate.DegreeTransfer.P004.m1588), (EN.Certificate.SharedKeys.v16343, EN.Certificate.DegreeTransfer.P005.m1601), (EN.Certificate.SharedKeys.v16520, EN.Certificate.DegreeTransfer.P004.m1566), (EN.Certificate.SharedKeys.v16573, EN.Certificate.DegreeTransfer.P004.m1537), (EN.Certificate.SharedKeys.v17665, EN.Certificate.DegreeTransfer.P004.m1581), (EN.Certificate.SharedKeys.v17697, EN.Certificate.DegreeTransfer.P004.m1538), (EN.Certificate.SharedKeys.v17784, EN.Certificate.DegreeTransfer.P004.m1567), (EN.Certificate.SharedKeys.v17822, EN.Certificate.DegreeTransfer.P004.m1539), (EN.Certificate.SharedKeys.v18210, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18249, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18627, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19052, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18210, EN.Certificate.DegreeTransfer.P005.m1603), (EN.Certificate.SharedKeys.v18249, EN.Certificate.DegreeTransfer.P004.m1552), (EN.Certificate.SharedKeys.v18627, EN.Certificate.DegreeTransfer.P005.m1602), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1553), (EN.Certificate.SharedKeys.v19052, EN.Certificate.DegreeTransfer.P004.m1585), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1554), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1575), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1555), (EN.Certificate.SharedKeys.v20115, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20133, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20165, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20235, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20313, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_122_3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨122, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03961 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (364073) 67108864, #[(⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03962, EN.Certificate.DegreeTransfer.P004.m1592), (EN.Certificate.SharedKeys.v16691, EN.Certificate.DegreeTransfer.P004.m1593), (EN.Certificate.SharedKeys.v16741, EN.Certificate.DegreeTransfer.P004.m1540), (EN.Certificate.SharedKeys.v16908, EN.Certificate.DegreeTransfer.P005.m1609), (EN.Certificate.SharedKeys.v16966, EN.Certificate.DegreeTransfer.P004.m1541), (EN.Certificate.SharedKeys.v18077, EN.Certificate.DegreeTransfer.P004.m1582), (EN.Certificate.SharedKeys.v18149, EN.Certificate.DegreeTransfer.P004.m1542), (EN.Certificate.SharedKeys.v18461, EN.Certificate.DegreeTransfer.P004.m1569), (EN.Certificate.SharedKeys.v18551, EN.Certificate.DegreeTransfer.P004.m1543), (EN.Certificate.SharedKeys.v18210, EN.Certificate.DegreeTransfer.P004.m1597), (EN.Certificate.SharedKeys.v18249, EN.Certificate.DegreeTransfer.P004.m1544), (EN.Certificate.SharedKeys.v18627, EN.Certificate.DegreeTransfer.P004.m1596), (EN.Certificate.SharedKeys.v18675, EN.Certificate.DegreeTransfer.P004.m1545), (EN.Certificate.SharedKeys.v19052, EN.Certificate.DegreeTransfer.P004.m1583), (EN.Certificate.SharedKeys.v19097, EN.Certificate.DegreeTransfer.P004.m1546), (EN.Certificate.SharedKeys.v19549, EN.Certificate.DegreeTransfer.P004.m1571), (EN.Certificate.SharedKeys.v19604, EN.Certificate.DegreeTransfer.P004.m1547), (EN.Certificate.SharedKeys.v18925, EN.Certificate.DegreeTransfer.P004.m1594), (EN.Certificate.SharedKeys.v19386, EN.Certificate.DegreeTransfer.P004.m1556), (EN.Certificate.SharedKeys.v18973, EN.Certificate.DegreeTransfer.P004.m1576), (EN.Certificate.SharedKeys.v19448, EN.Certificate.DegreeTransfer.P004.m1557), (EN.Certificate.SharedKeys.v20012, EN.Certificate.DegreeTransfer.P004.m1586), (EN.Certificate.SharedKeys.v20032, EN.Certificate.DegreeTransfer.P004.m1558), (EN.Certificate.SharedKeys.v20063, EN.Certificate.DegreeTransfer.P004.m1577), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P004.m1559), (EN.Certificate.SharedKeys.v20115, EN.Certificate.DegreeTransfer.P004.m1591), (EN.Certificate.SharedKeys.v20133, EN.Certificate.DegreeTransfer.P004.m1560), (EN.Certificate.SharedKeys.v20165, EN.Certificate.DegreeTransfer.P004.m1578), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P004.m1561), (EN.Certificate.SharedKeys.v20235, EN.Certificate.DegreeTransfer.P004.m1587), (EN.Certificate.SharedKeys.v20274, EN.Certificate.DegreeTransfer.P004.m1562), (EN.Certificate.SharedKeys.v20313, EN.Certificate.DegreeTransfer.P004.m1579), (EN.Certificate.SharedKeys.v20361, EN.Certificate.DegreeTransfer.P004.m1563)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_122_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (364073) 67108864, #[(⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 122, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2858, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2924, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6840, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7088, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7154, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00087 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3064305) 67108864, #[(⟨3, 7, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 3, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00089, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00302, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00539, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00607, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00692, EN.Certificate.DegreeTransfer.P001.m0480)]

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00087 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3278157) 67108864, #[(⟨3, 7, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[2, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00090, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00298, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00539, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00600, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00692, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00087 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3076073) 33554432, #[(⟨3, 7, 0, 0, #[1, 2, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00088, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00458, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00600, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00607, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00692, EN.Certificate.DegreeTransfer.P001.m0480)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-632151) 67108864, #[(⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00288, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01118, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01456, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02042, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02286, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02563, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02799, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03344, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2538639) 67108864, #[(⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00298, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00886, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01456, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02286, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02430, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02799, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02929, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03344, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (332499) 33554432, #[(⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00287, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01171, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01529, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02042, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02286, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02929, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03344, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00285 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (803323) 67108864, #[(⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00286, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01963, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02430, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02563, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02799, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02929, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03344, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1069453) 33554432, #[(⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00302, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00890, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01460, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02290, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02434, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02941, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03353, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2089369) 67108864, #[(⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00298, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01119, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01460, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02290, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02564, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03107, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03353, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1215581) 33554432, #[(⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00297, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01180, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01538, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02047, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02290, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02733, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02941, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03107, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03353, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00295 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-607571) 33554432, #[(⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00296, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01967, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02434, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02564, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02804, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02733, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02941, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03107, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03353, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-375561) 33554432, #[(⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01118, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03972, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04258, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05887, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06073, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06408, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08661, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08913, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08914, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09618, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10220, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10626, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10875, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (778309) 67108864, #[(⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01119, EN.Certificate.DegreeTransfer.P002.m0651), (EN.Certificate.SharedKeys.v03971, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04258, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05887, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05495, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06408, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08342, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08913, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06074, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08662, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08914, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09617, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10220, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10625, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10875, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-14545) 33554432, #[(⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01117, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04908, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05218, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05219, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05887, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08232, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08342, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08661, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08913, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08662, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08914, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10357, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10625, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10626, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10875, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-121371) 4194304, #[(⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01115, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05072, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06074, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06409, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08662, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08914, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09512, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09617, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09618, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10220, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10357, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10625, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10626, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10875, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01114 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (149677) 67108864, #[(⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01116, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05070, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05495, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06073, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06408, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08232, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08342, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08661, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08913, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09512, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09617, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09618, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10220, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10357, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10625, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10626, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10875, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1797469) 67108864, #[(⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00890, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03837, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04130, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04645, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04856, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05743, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04856, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05743, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07328, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07914, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07951, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08160, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-104763) 67108864, #[(⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00886, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03971, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04130, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04564, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04645, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05495, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06659, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05495, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06659, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07714, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07914, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08070, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08160, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (121009) 33554432, #[(⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00885, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04001, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04153, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04564, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04645, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05583, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05743, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06659, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05583, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05743, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06659, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07751, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07951, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08070, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08160, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00883 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (812459) 67108864, #[(⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00884, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04786, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04856, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05495, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05691, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05583, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05743, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06659, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06859, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07218, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07328, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07714, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07914, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07751, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07951, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08070, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08160, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (812459) 67108864, #[(⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1523063) 67108864, #[(⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03972, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15975, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16046, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16485, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16579, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17823, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16744, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18155, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18252, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16744, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18155, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18252, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19404, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19466, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20072, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20391, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20174, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20441, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20534, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20640, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-261921) 67108864, #[(⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03971, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16022, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16046, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16485, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16527, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16579, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17786, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17823, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16912, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18467, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18633, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16912, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18467, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18633, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18986, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19466, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20362, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20391, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20414, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20441, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20582, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20640, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (919881) 67108864, #[(⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03970, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16230, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16304, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16437, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16485, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17786, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17823, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18083, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18155, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18467, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19098, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18083, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18155, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18467, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19098, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20033, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20072, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20362, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20391, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20486, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20534, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20582, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20640, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-402599) 33554432, #[(⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03969, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16282, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16527, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16579, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17786, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17823, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18216, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18252, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18633, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19098, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18216, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18252, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18633, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19098, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20135, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20174, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20414, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20441, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20486, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20534, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20582, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20640, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03967 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (835305) 67108864, #[(⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03968, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16694, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16744, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16912, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16969, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18083, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18155, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18467, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18557, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18216, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18252, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18633, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18678, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19098, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19153, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19605, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19671, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18938, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19404, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18986, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19466, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20033, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20072, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20362, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20391, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20135, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20174, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20414, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20441, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20486, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20534, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20582, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20640, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row14 : WeightedRow := ⟨mkRat (835305) 67108864, #[(⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00107 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2349315) 67108864, #[(⟨3, 7, 0, 1, #[2, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[3, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00111, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00326, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00572, EN.Certificate.DegreeTransfer.P001.m0478), (EN.Certificate.SharedKeys.v00573, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00715, EN.Certificate.DegreeTransfer.P001.m0480)]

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

end EN.Certificate.ReplayDegreeRows.Rows02160
end
