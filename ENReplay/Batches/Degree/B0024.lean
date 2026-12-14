module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P004
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplaySevenTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import ENReplay.Keys.P000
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
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows01536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-371005) 16777216, #[(⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00209, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00779, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01155, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01318, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02079, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01884, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02127, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02646, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03043, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1294215) 67108864, #[(⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 58, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00197, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01050, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01884, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01350, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02127, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02528, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02646, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02716, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03043, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00196 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (738115) 67108864, #[(⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 13, 0, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 58, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00198, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01027, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01318, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01858, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02079, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02528, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02646, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02716, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03043, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (382237) 33554432, #[(⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00801, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03810, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v03997, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04091, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04589, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04775, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04775, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07154, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07527, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07677, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08039, EN.Certificate.DegreeTransfer.P001.m0500)]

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
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2702649) 67108864, #[(⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00800, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03880, EN.Certificate.DegreeTransfer.P001.m0519), (EN.Certificate.SharedKeys.v03997, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04508, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04589, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05006, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06255, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05006, EN.Certificate.DegreeTransfer.P001.m0521), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06255, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07437, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07527, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07839, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08039, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-962959) 33554432, #[(⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00799, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03915, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04091, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04508, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04589, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05448, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06255, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05448, EN.Certificate.DegreeTransfer.P004.m1303), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06255, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07593, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07677, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07839, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08039, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-16095) 2097152, #[(⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00798, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04719, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04775, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05006, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05448, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06255, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07036, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07154, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07437, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07527, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07593, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07677, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07839, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08039, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00797 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-16095) 2097152, #[(⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00798, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04719, EN.Certificate.DegreeTransfer.P001.m0522), (EN.Certificate.SharedKeys.v04775, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05006, EN.Certificate.DegreeTransfer.P001.m0520), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05448, EN.Certificate.DegreeTransfer.P004.m1302), (EN.Certificate.SharedKeys.v05580, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06255, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06507, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07036, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07154, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07437, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07527, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07593, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07677, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07839, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08039, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (398704986526240043652410527629) 10141204801825835211973625643008, #[(⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3899, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03810, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15943, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15979, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15994, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16156, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16189, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16189, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16189, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17473, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17535, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17561, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17618, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-46041277041765117505864493303) 10141204801825835211973625643008, #[(⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03809, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15958, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15979, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16142, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16156, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17520, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17535, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17587, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17618, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-93750433452173743947569405631430163) 6928187166872959493434445777785061376, #[(⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 3964, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03808, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15966, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15994, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16142, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16156, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1354), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1356), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17546, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17561, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17587, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17618, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-79353) 16777216, #[(⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03807, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16179, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16189, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16777, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16777, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17455, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17473, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17520, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17535, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17546, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17561, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17587, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17618, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-79353) 16777216, #[(⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03807, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16179, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16189, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16777, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16777, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17455, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17473, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17520, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17535, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17546, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17561, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17587, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17618, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03806 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-79353) 16777216, #[(⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03807, EN.Certificate.DegreeTransfer.P004.m1360), (EN.Certificate.SharedKeys.v16179, EN.Certificate.DegreeTransfer.P004.m1361), (EN.Certificate.SharedKeys.v16189, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16264, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16338, EN.Certificate.DegreeTransfer.P004.m1353), (EN.Certificate.SharedKeys.v16359, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16556, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16593, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16777, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16777, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16801, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17061, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17092, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17116, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17147, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17327, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17366, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17455, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17473, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17520, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17535, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17546, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17561, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17587, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17618, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00003 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-929281) 16777216, #[(⟨2, 1, 0, 0, #[0, 3]⟩, 1), (⟨2, 1, 0, 0, #[0, 4]⟩, -1), (⟨3, 3, 0, 0, #[3, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00004, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00043, EN.Certificate.DegreeTransfer.P001.m0470), (EN.Certificate.SharedKeys.v00081, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 3]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00003 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2943215) 67108864, #[(⟨2, 1, 0, 0, #[0, 3]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[0, 3, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 3, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00008, EN.Certificate.DegreeTransfer.P001.m0469), (EN.Certificate.SharedKeys.v00024, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00081, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00038 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (926473) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[3, 0, 1]⟩, -1), (⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00044, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00134, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00300, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00420, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00606, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00038 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2892361) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 2]⟩, -1), (⟨4, 13, 2, 2, #[2, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00039, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00248, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00420, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00484, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00606, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00038 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-9948771) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00041, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00175, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00300, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00484, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00606, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-151683) 16777216, #[(⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00249, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00822, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01258, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01387, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02164, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01968, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02253, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1798999) 67108864, #[(⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 29, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00248, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00870, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01258, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01916, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02164, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01418, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02253, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1325335) 33554432, #[(⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 58, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00247, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01093, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01387, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01916, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02164, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02518, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0459)]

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
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00245 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2915365) 67108864, #[(⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00246, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01006, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01968, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01418, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02253, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02518, EN.Certificate.DegreeTransfer.P001.m0473), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00037 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4200507) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00043, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00133, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00299, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00418, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00605, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00037 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8323059) 67108864, #[(⟨3, 3, 0, 0, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00040, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00173, EN.Certificate.DegreeTransfer.P001.m0583), (EN.Certificate.SharedKeys.v00299, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00477, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00605, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00037 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-193279) 1048576, #[(⟨3, 3, 0, 0, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00038, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00245, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00418, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00477, EN.Certificate.DegreeTransfer.P001.m0582), (EN.Certificate.SharedKeys.v00605, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-400545) 67108864, #[(⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 1]⟩, -1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00134, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00734, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v00888, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00953, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01536, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00955, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01537, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01633, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01787, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (10385) 8388608, #[(⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00128, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00821, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00955, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01289, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01537, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01385, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01633, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01706, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01787, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (929891) 67108864, #[(⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00131, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00761, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00888, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01288, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01536, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01289, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01537, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01706, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01787, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00127 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (844635) 33554432, #[(⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00129, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00818, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00953, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01288, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01536, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01385, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01633, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01706, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01787, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (119773) 67108864, #[(⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00822, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03816, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04029, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04601, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04788, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05310, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04821, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05345, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07161, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07534, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2772723) 67108864, #[(⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00821, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03887, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v04029, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04519, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04601, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05018, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05310, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05050, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05345, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07444, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07534, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (597683) 33554432, #[(⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00820, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03928, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04103, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04519, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04601, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05453, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (2966581) 67108864, #[(⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00819, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04700, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04788, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05018, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05310, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05415, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07043, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07161, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07444, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07534, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00817 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4388115) 67108864, #[(⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00818, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v04731, EN.Certificate.DegreeTransfer.P001.m0515), (EN.Certificate.SharedKeys.v04821, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05050, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05345, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05453, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05622, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06304, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06556, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07043, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07161, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07444, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07534, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07684, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07846, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08046, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (48493) 8388608, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00133, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00733, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00887, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00952, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00952, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (828835) 67108864, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00130, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00760, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00887, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01287, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01287, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01705, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-187213) 33554432, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00127, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00817, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00952, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01287, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01383, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01705, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P001.m0591)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00126 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-187213) 33554432, #[(⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00127, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00817, EN.Certificate.DegreeTransfer.P001.m0598), (EN.Certificate.SharedKeys.v00952, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01287, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01535, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01383, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01705, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01786, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-193055) 8388608, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 31, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00734, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03788, EN.Certificate.DegreeTransfer.P004.m1369), (EN.Certificate.SharedKeys.v03835, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v03855, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v03855, EN.Certificate.DegreeTransfer.P003.m1211), (EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04181, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04395, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v03857, EN.Certificate.DegreeTransfer.P004.m1370), (EN.Certificate.SharedKeys.v04152, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04427, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04475, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (53435) 67108864, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 61, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00728, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03815, EN.Certificate.DegreeTransfer.P004.m1371), (EN.Certificate.SharedKeys.v03857, EN.Certificate.DegreeTransfer.P004.m1370), (EN.Certificate.SharedKeys.v04070, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04152, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P004.m1295), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P003.m1219), (EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04351, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04427, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04449, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04475, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (510331) 67108864, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00731, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v03796, EN.Certificate.DegreeTransfer.P003.m1223), (EN.Certificate.SharedKeys.v03835, EN.Certificate.DegreeTransfer.P003.m1208), (EN.Certificate.SharedKeys.v04069, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04069, EN.Certificate.DegreeTransfer.P003.m1225), (EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P003.m1212), (EN.Certificate.SharedKeys.v04319, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04395, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04070, EN.Certificate.DegreeTransfer.P003.m1227), (EN.Certificate.SharedKeys.v04152, EN.Certificate.DegreeTransfer.P003.m1216), (EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P003.m1229), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1220), (EN.Certificate.SharedKeys.v04449, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04475, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-109825) 67108864, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00729, EN.Certificate.DegreeTransfer.P004.m1372), (EN.Certificate.SharedKeys.v03812, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03855, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04069, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04099, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04181, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04319, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04395, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04351, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04427, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04449, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04475, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00727 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-109825) 67108864, #[(⟨5, 15, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 15, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00729, EN.Certificate.DegreeTransfer.P004.m1372), (EN.Certificate.SharedKeys.v03812, EN.Certificate.DegreeTransfer.P003.m1232), (EN.Certificate.SharedKeys.v03855, EN.Certificate.DegreeTransfer.P003.m1209), (EN.Certificate.SharedKeys.v04069, EN.Certificate.DegreeTransfer.P003.m1224), (EN.Certificate.SharedKeys.v04151, EN.Certificate.DegreeTransfer.P003.m1210), (EN.Certificate.SharedKeys.v04099, EN.Certificate.DegreeTransfer.P003.m1233), (EN.Certificate.SharedKeys.v04181, EN.Certificate.DegreeTransfer.P003.m1213), (EN.Certificate.SharedKeys.v04319, EN.Certificate.DegreeTransfer.P003.m1226), (EN.Certificate.SharedKeys.v04395, EN.Certificate.DegreeTransfer.P003.m1214), (EN.Certificate.SharedKeys.v04101, EN.Certificate.DegreeTransfer.P003.m1234), (EN.Certificate.SharedKeys.v04183, EN.Certificate.DegreeTransfer.P003.m1217), (EN.Certificate.SharedKeys.v04320, EN.Certificate.DegreeTransfer.P003.m1228), (EN.Certificate.SharedKeys.v04396, EN.Certificate.DegreeTransfer.P003.m1218), (EN.Certificate.SharedKeys.v04351, EN.Certificate.DegreeTransfer.P003.m1235), (EN.Certificate.SharedKeys.v04427, EN.Certificate.DegreeTransfer.P003.m1221), (EN.Certificate.SharedKeys.v04449, EN.Certificate.DegreeTransfer.P003.m1230), (EN.Certificate.SharedKeys.v04475, EN.Certificate.DegreeTransfer.P003.m1222)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1042492596587273677631432068300708303) 24288266630011289939358529204009304064, #[(⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03816, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15944, EN.Certificate.DegreeTransfer.P004.m1304), (EN.Certificate.SharedKeys.v15984, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16158, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16191, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16317, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16196, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16196, EN.Certificate.DegreeTransfer.P004.m1320), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v16808, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17100, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17474, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17536, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17619, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_61_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-47139031106913055732738442820771961) 1734876187857949281382752086000664576, #[(⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 249, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03815, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15959, EN.Certificate.DegreeTransfer.P004.m1336), (EN.Certificate.SharedKeys.v15984, EN.Certificate.DegreeTransfer.P004.m1305), (EN.Certificate.SharedKeys.v16144, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16158, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16266, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16317, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1344), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P004.m1321), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17069, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17100, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17521, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17536, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17619, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_61_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-93798133245968923056670216622317231) 12144133315005644969679264602004652032, #[(⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 250, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03814, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v15968, EN.Certificate.DegreeTransfer.P004.m1352), (EN.Certificate.SharedKeys.v15996, EN.Certificate.DegreeTransfer.P004.m1306), (EN.Certificate.SharedKeys.v16144, EN.Certificate.DegreeTransfer.P004.m1337), (EN.Certificate.SharedKeys.v16158, EN.Certificate.DegreeTransfer.P004.m1307), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16339, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16339, EN.Certificate.DegreeTransfer.P004.m1374), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1322), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1345), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1323), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17619, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_61_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-101653668775829832550333352491822003) 16192177753340859959572352802672869376, #[(⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2355, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03813, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v16176, EN.Certificate.DegreeTransfer.P004.m1375), (EN.Certificate.SharedKeys.v16191, EN.Certificate.DegreeTransfer.P004.m1308), (EN.Certificate.SharedKeys.v16266, EN.Certificate.DegreeTransfer.P004.m1338), (EN.Certificate.SharedKeys.v16317, EN.Certificate.DegreeTransfer.P004.m1309), (EN.Certificate.SharedKeys.v16333, EN.Certificate.DegreeTransfer.P004.m1365), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P004.m1310), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P004.m1339), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P004.m1311), (EN.Certificate.SharedKeys.v16778, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16778, EN.Certificate.DegreeTransfer.P004.m1363), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P004.m1324), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P004.m1346), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1325), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P004.m1357), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1326), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1347), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1327), (EN.Certificate.SharedKeys.v17456, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17474, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17521, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17536, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17619, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.Extensions.x4_61_3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows01584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (369507) 33554432, #[(⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03812, EN.Certificate.DegreeTransfer.P004.m1366), (EN.Certificate.SharedKeys.v16181, EN.Certificate.DegreeTransfer.P004.m1367), (EN.Certificate.SharedKeys.v16196, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16339, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16778, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16784, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16808, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17069, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17100, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17456, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17474, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17521, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17536, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17619, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨61, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03811 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (369507) 33554432, #[(⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 61, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2355, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2428, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2941, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3899, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3962, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03812, EN.Certificate.DegreeTransfer.P004.m1366), (EN.Certificate.SharedKeys.v16181, EN.Certificate.DegreeTransfer.P004.m1367), (EN.Certificate.SharedKeys.v16196, EN.Certificate.DegreeTransfer.P004.m1312), (EN.Certificate.SharedKeys.v16271, EN.Certificate.DegreeTransfer.P004.m1340), (EN.Certificate.SharedKeys.v16322, EN.Certificate.DegreeTransfer.P004.m1313), (EN.Certificate.SharedKeys.v16339, EN.Certificate.DegreeTransfer.P004.m1373), (EN.Certificate.SharedKeys.v16365, EN.Certificate.DegreeTransfer.P004.m1314), (EN.Certificate.SharedKeys.v16563, EN.Certificate.DegreeTransfer.P004.m1341), (EN.Certificate.SharedKeys.v16600, EN.Certificate.DegreeTransfer.P004.m1315), (EN.Certificate.SharedKeys.v16778, EN.Certificate.DegreeTransfer.P004.m1362), (EN.Certificate.SharedKeys.v16802, EN.Certificate.DegreeTransfer.P004.m1316), (EN.Certificate.SharedKeys.v17062, EN.Certificate.DegreeTransfer.P004.m1342), (EN.Certificate.SharedKeys.v17093, EN.Certificate.DegreeTransfer.P004.m1317), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P004.m1355), (EN.Certificate.SharedKeys.v17148, EN.Certificate.DegreeTransfer.P004.m1318), (EN.Certificate.SharedKeys.v17328, EN.Certificate.DegreeTransfer.P004.m1343), (EN.Certificate.SharedKeys.v17367, EN.Certificate.DegreeTransfer.P004.m1319), (EN.Certificate.SharedKeys.v16784, EN.Certificate.DegreeTransfer.P004.m1368), (EN.Certificate.SharedKeys.v16808, EN.Certificate.DegreeTransfer.P004.m1328), (EN.Certificate.SharedKeys.v17069, EN.Certificate.DegreeTransfer.P004.m1348), (EN.Certificate.SharedKeys.v17100, EN.Certificate.DegreeTransfer.P004.m1329), (EN.Certificate.SharedKeys.v17124, EN.Certificate.DegreeTransfer.P004.m1358), (EN.Certificate.SharedKeys.v17155, EN.Certificate.DegreeTransfer.P004.m1330), (EN.Certificate.SharedKeys.v17336, EN.Certificate.DegreeTransfer.P004.m1349), (EN.Certificate.SharedKeys.v17375, EN.Certificate.DegreeTransfer.P004.m1331), (EN.Certificate.SharedKeys.v17456, EN.Certificate.DegreeTransfer.P004.m1364), (EN.Certificate.SharedKeys.v17474, EN.Certificate.DegreeTransfer.P004.m1332), (EN.Certificate.SharedKeys.v17521, EN.Certificate.DegreeTransfer.P004.m1350), (EN.Certificate.SharedKeys.v17536, EN.Certificate.DegreeTransfer.P004.m1333), (EN.Certificate.SharedKeys.v17547, EN.Certificate.DegreeTransfer.P004.m1359), (EN.Certificate.SharedKeys.v17562, EN.Certificate.DegreeTransfer.P004.m1334), (EN.Certificate.SharedKeys.v17588, EN.Certificate.DegreeTransfer.P004.m1351), (EN.Certificate.SharedKeys.v17619, EN.Certificate.DegreeTransfer.P004.m1335)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_61_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00062 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-10212685) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[3, 0, 0]⟩, -1), (⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -2), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00066, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00157, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00358, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00358, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00630, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8849053) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00063, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00210, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00358, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00509, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00630, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00062 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-8849053) 67108864, #[(⟨3, 3, 0, 1, #[2, 0, 0]⟩, 1), (⟨3, 3, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00063, EN.Certificate.DegreeTransfer.P001.m0599), (EN.Certificate.SharedKeys.v00210, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00358, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00509, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00630, EN.Certificate.DegreeTransfer.P001.m0447)]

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
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-303109) 33554432, #[(⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00158, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00746, EN.Certificate.DegreeTransfer.P001.m0584), (EN.Certificate.SharedKeys.v00920, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00920, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01553, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00967, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01803, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (191199) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 29, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00152, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00837, EN.Certificate.DegreeTransfer.P001.m0592), (EN.Certificate.SharedKeys.v00967, EN.Certificate.DegreeTransfer.P001.m0588), (EN.Certificate.SharedKeys.v01326, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01326, EN.Certificate.DegreeTransfer.P001.m0594), (EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01722, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01803, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (690609) 33554432, #[(⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00154, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00781, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00920, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01305, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01553, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01326, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01722, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01803, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00151 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (690609) 33554432, #[(⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00154, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00781, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00920, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01305, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01553, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01326, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01574, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01722, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01803, EN.Certificate.DegreeTransfer.P001.m0591)]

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-790485) 67108864, #[(⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 61, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 923, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00838, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03822, EN.Certificate.DegreeTransfer.P001.m0501), (EN.Certificate.SharedKeys.v04035, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04108, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04606, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v04801, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v04801, EN.Certificate.DegreeTransfer.P001.m0505), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07167, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07540, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1453363) 67108864, #[(⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 121, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00837, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03892, EN.Certificate.DegreeTransfer.P001.m0509), (EN.Certificate.SharedKeys.v04035, EN.Certificate.DegreeTransfer.P001.m0502), (EN.Certificate.SharedKeys.v04524, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04606, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05025, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05025, EN.Certificate.DegreeTransfer.P001.m0511), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P001.m0506), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07450, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07540, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1153877) 16777216, #[(⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00836, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v03934, EN.Certificate.DegreeTransfer.P001.m0513), (EN.Certificate.SharedKeys.v04108, EN.Certificate.DegreeTransfer.P001.m0503), (EN.Certificate.SharedKeys.v04524, EN.Certificate.DegreeTransfer.P001.m0510), (EN.Certificate.SharedKeys.v04606, EN.Certificate.DegreeTransfer.P001.m0504), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P001.m0514), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0507), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0512), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0508), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (173863) 16777216, #[(⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00835, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04712, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04801, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05025, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07049, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07167, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07450, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07540, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P001.m0500)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00834 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (173863) 16777216, #[(⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00835, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v04712, EN.Certificate.DegreeTransfer.P001.m0485), (EN.Certificate.SharedKeys.v04801, EN.Certificate.DegreeTransfer.P001.m0486), (EN.Certificate.SharedKeys.v05025, EN.Certificate.DegreeTransfer.P001.m0487), (EN.Certificate.SharedKeys.v05317, EN.Certificate.DegreeTransfer.P001.m0488), (EN.Certificate.SharedKeys.v05427, EN.Certificate.DegreeTransfer.P001.m0489), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P001.m0490), (EN.Certificate.SharedKeys.v06269, EN.Certificate.DegreeTransfer.P001.m0491), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P001.m0492), (EN.Certificate.SharedKeys.v07049, EN.Certificate.DegreeTransfer.P001.m0493), (EN.Certificate.SharedKeys.v07167, EN.Certificate.DegreeTransfer.P001.m0494), (EN.Certificate.SharedKeys.v07450, EN.Certificate.DegreeTransfer.P001.m0495), (EN.Certificate.SharedKeys.v07540, EN.Certificate.DegreeTransfer.P001.m0496), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P001.m0497), (EN.Certificate.SharedKeys.v07690, EN.Certificate.DegreeTransfer.P001.m0498), (EN.Certificate.SharedKeys.v07852, EN.Certificate.DegreeTransfer.P001.m0499), (EN.Certificate.SharedKeys.v08052, EN.Certificate.DegreeTransfer.P001.m0500)]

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

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4337909) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, -1), (⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00157, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00745, EN.Certificate.DegreeTransfer.P003.m1205), (EN.Certificate.SharedKeys.v00919, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v00919, EN.Certificate.DegreeTransfer.P001.m0586), (EN.Certificate.SharedKeys.v01552, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v00965, EN.Certificate.DegreeTransfer.P003.m1206), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0590), (EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00150 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4713005) 67108864, #[(⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, 1), (⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00153, EN.Certificate.DegreeTransfer.P001.m0600), (EN.Certificate.SharedKeys.v00780, EN.Certificate.DegreeTransfer.P001.m0596), (EN.Certificate.SharedKeys.v00919, EN.Certificate.DegreeTransfer.P001.m0585), (EN.Certificate.SharedKeys.v01304, EN.Certificate.DegreeTransfer.P001.m0597), (EN.Certificate.SharedKeys.v01552, EN.Certificate.DegreeTransfer.P001.m0587), (EN.Certificate.SharedKeys.v01324, EN.Certificate.DegreeTransfer.P001.m0593), (EN.Certificate.SharedKeys.v01572, EN.Certificate.DegreeTransfer.P001.m0589), (EN.Certificate.SharedKeys.v01721, EN.Certificate.DegreeTransfer.P001.m0595), (EN.Certificate.SharedKeys.v01802, EN.Certificate.DegreeTransfer.P001.m0591)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows01584
end
