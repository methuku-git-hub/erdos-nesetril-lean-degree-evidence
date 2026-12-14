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
public import ENReplay.DegreeTransfer.P001
public import EN.Certificate.ReplayDegreeDirect
public import ENReplay.Keys.P000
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
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-639263) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00936, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03849, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04144, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04168, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04658, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04874, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04874, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07943, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07975, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (289275) 33554432, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00932, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03986, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04144, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04578, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04658, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07743, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07943, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08101, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1528445) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00929, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04011, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04168, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04578, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04658, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07975, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08101, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (1639867) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00926, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04809, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04874, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07240, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07743, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07943, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07975, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08101, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (1639867) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00926, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04809, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04874, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05525, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05726, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05602, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05773, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06703, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06903, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07240, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07350, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07743, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07943, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07775, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07975, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08101, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08191, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-262167) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00418, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00952, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02368, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02431, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-84467) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00414, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01253, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02160, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02368, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-84467) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00414, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01253, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01631, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02160, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02368, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-345069) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00412, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01839, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02431, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02635, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02939, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03229, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03475, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-514655) 8388608, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00952, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03854, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04180, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04180, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04669, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04886, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (3345447) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00947, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04023, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04180, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04596, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04669, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (3345447) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00947, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04023, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04180, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04596, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04669, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-1747789) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00944, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04751, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04852, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05539, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05740, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06710, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06910, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07246, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-3798951) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00942, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04816, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04886, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05616, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05780, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06741, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06941, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07246, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07356, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07781, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07981, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08107, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08197, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (147313) 8388608, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00965, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03859, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04186, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04186, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04674, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04868, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04868, EN.Certificate.DegreeTransfer.P001.m0601), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07362, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-4058111) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00961, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04030, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04186, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04602, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04674, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-4058111) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00961, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04030, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04186, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04602, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04674, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-553343) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00958, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04764, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04868, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07252, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07362, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-553343) 67108864, #[(⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00958, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04764, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04868, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05553, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05752, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06716, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06916, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07252, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07362, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07788, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07988, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08113, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08203, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-1574029) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00442, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00980, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01651, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01651, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02383, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02488, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03503, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (329721) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00438, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01227, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01651, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02176, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02383, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02690, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03257, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03503, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (329721) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00438, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01227, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01651, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02176, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02383, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02690, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03257, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03503, EN.Certificate.DegreeTransfer.P001.m0530)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (-7386271) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00436, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01892, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02488, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02690, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02690, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02994, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03257, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03503, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-179771) 33554432, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00980, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03864, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04191, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04191, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04678, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04880, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06935, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04890, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06960, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07379, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (25017) 16777216, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00975, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04036, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04191, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04607, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04678, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05567, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06735, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06935, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05630, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06760, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06960, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08127, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (25017) 16777216, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00975, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04036, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04191, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04607, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04678, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05567, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06735, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06935, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05630, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06760, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06960, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08127, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (6109991) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00972, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04776, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04880, EN.Certificate.DegreeTransfer.P001.m0578), (EN.Certificate.SharedKeys.v05567, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05567, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05766, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06735, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06935, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07269, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07379, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08127, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-331763) 16777216, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00970, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04828, EN.Certificate.DegreeTransfer.P001.m0579), (EN.Certificate.SharedKeys.v04890, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05630, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05630, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05790, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06760, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06960, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07269, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07379, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07815, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08015, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08127, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08217, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-1834305) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 3]⟩, -1), (⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00072, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00466, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00591, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00591, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00679, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-408923) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00076, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00276, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00526, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00591, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00679, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-408923) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00076, EN.Certificate.DegreeTransfer.P001.m0603), (EN.Certificate.SharedKeys.v00276, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00526, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00591, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00679, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-439271) 16777216, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00466, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00993, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01672, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01672, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02399, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02501, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P001.m0605)]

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

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (512163) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00462, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01172, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01672, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02213, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02399, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P001.m0605)]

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

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (512163) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00462, EN.Certificate.DegreeTransfer.P001.m0571), (EN.Certificate.SharedKeys.v01172, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01672, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02213, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02399, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P001.m0605)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-2347335) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00460, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02019, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02501, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02727, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03070, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03269, EN.Certificate.DegreeTransfer.P001.m0606), (EN.Certificate.SharedKeys.v03515, EN.Certificate.DegreeTransfer.P001.m0605)]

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-707981) 33554432, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00993, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03869, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04198, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04198, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04684, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v04895, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04895, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-73657) 33554432, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00989, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04050, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04198, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04620, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04684, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08133, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-73657) 33554432, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00989, EN.Certificate.DegreeTransfer.P001.m0576), (EN.Certificate.SharedKeys.v04050, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04198, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04620, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04684, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08133, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (83913) 8388608, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00986, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04846, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04895, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07292, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08133, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (83913) 8388608, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00986, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04846, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04895, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05665, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05809, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06805, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07005, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07292, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07402, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07861, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08061, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08133, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08223, EN.Certificate.DegreeTransfer.P001.m0553)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0441), (EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-7124639) 67108864, #[(⟨2, 1, 0, 0, #[1, 1]⟩, 1), (⟨2, 1, 0, 0, #[1, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00007, EN.Certificate.DegreeTransfer.P001.m0441), (EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00084, EN.Certificate.DegreeTransfer.P001.m0443)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (1258231) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00022, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00168, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00280, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00475, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00580, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-670729) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00019, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00226, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00403, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00475, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00580, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-4098063) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00120, EN.Certificate.DegreeTransfer.P001.m0471), (EN.Certificate.SharedKeys.v00280, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00403, EN.Certificate.DegreeTransfer.P001.m0472), (EN.Certificate.SharedKeys.v00580, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-4869337) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00217, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01012, EN.Certificate.DegreeTransfer.P001.m0474), (EN.Certificate.SharedKeys.v01960, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v01419, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02242, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02516, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-35305) 33554432, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00226, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00864, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01239, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01902, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02150, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01419, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02242, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (-215893) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00236, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00805, EN.Certificate.DegreeTransfer.P001.m0452), (EN.Certificate.SharedKeys.v01239, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01373, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02150, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01960, EN.Certificate.DegreeTransfer.P001.m0456), (EN.Certificate.SharedKeys.v02242, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000



def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

def row0 : WeightedRow := ⟨mkRat (-2340943) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00220, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01074, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01373, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01902, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02150, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02516, EN.Certificate.DegreeTransfer.P001.m0467), (EN.Certificate.SharedKeys.v02718, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02775, EN.Certificate.DegreeTransfer.P001.m0517), (EN.Certificate.SharedKeys.v03056, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

def row1 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00031, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00119, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00399, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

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

def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

def row2 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00021, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00167, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00279, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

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

def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

def row3 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00018, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00216, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00399, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00474, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00579, EN.Certificate.DegreeTransfer.P001.m0447)]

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

def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

def row4 : WeightedRow := ⟨mkRat (-64847) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00168, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v00753, EN.Certificate.DegreeTransfer.P001.m0465), (EN.Certificate.SharedKeys.v01108, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01833, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02029, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01282, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02031, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02626, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

def row5 : WeightedRow := ⟨mkRat (-4350741) 67108864, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00163, EN.Certificate.DegreeTransfer.P001.m0464), (EN.Certificate.SharedKeys.v01007, EN.Certificate.DegreeTransfer.P001.m0468), (EN.Certificate.SharedKeys.v01835, EN.Certificate.DegreeTransfer.P001.m0607), (EN.Certificate.SharedKeys.v01282, EN.Certificate.DegreeTransfer.P001.m0466), (EN.Certificate.SharedKeys.v02031, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02514, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02621, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02626, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P001.m0459)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

def row6 : WeightedRow := ⟨mkRat (157275) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00170, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00750, EN.Certificate.DegreeTransfer.P001.m0484), (EN.Certificate.SharedKeys.v01108, EN.Certificate.DegreeTransfer.P001.m0453), (EN.Certificate.SharedKeys.v01273, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v02029, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v01835, EN.Certificate.DegreeTransfer.P001.m0607), (EN.Certificate.SharedKeys.v02031, EN.Certificate.DegreeTransfer.P001.m0457), (EN.Certificate.SharedKeys.v02621, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P001.m0459)]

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

def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

def row7 : WeightedRow := ⟨mkRat (-6311) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00165, EN.Certificate.DegreeTransfer.P001.m0451), (EN.Certificate.SharedKeys.v00998, EN.Certificate.DegreeTransfer.P001.m0460), (EN.Certificate.SharedKeys.v01273, EN.Certificate.DegreeTransfer.P001.m0454), (EN.Certificate.SharedKeys.v01833, EN.Certificate.DegreeTransfer.P001.m0461), (EN.Certificate.SharedKeys.v02029, EN.Certificate.DegreeTransfer.P001.m0455), (EN.Certificate.SharedKeys.v02514, EN.Certificate.DegreeTransfer.P001.m0462), (EN.Certificate.SharedKeys.v02621, EN.Certificate.DegreeTransfer.P001.m0458), (EN.Certificate.SharedKeys.v02626, EN.Certificate.DegreeTransfer.P001.m0463), (EN.Certificate.SharedKeys.v03022, EN.Certificate.DegreeTransfer.P001.m0459)]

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

def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

def row8 : WeightedRow := ⟨mkRat (139015) 67108864, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01012, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03897, EN.Certificate.DegreeTransfer.P001.m0609), (EN.Certificate.SharedKeys.v04209, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05066, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05821, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05409, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v06051, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v06382, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08616, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

def row9 : WeightedRow := ⟨mkRat (-6095727) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01007, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v03949, EN.Certificate.DegreeTransfer.P001.m0625), (EN.Certificate.SharedKeys.v04209, EN.Certificate.DegreeTransfer.P001.m0610), (EN.Certificate.SharedKeys.v05171, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05821, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v05968, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v08538, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06382, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v08313, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

def row10 : WeightedRow := ⟨mkRat (-35123) 2097152, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01003, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04694, EN.Certificate.DegreeTransfer.P001.m0633), (EN.Certificate.SharedKeys.v05066, EN.Certificate.DegreeTransfer.P001.m0611), (EN.Certificate.SharedKeys.v05171, EN.Certificate.DegreeTransfer.P001.m0626), (EN.Certificate.SharedKeys.v05821, EN.Certificate.DegreeTransfer.P001.m0612), (EN.Certificate.SharedKeys.v07011, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08538, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v07037, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08616, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08313, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

def row11 : WeightedRow := ⟨mkRat (-9412451) 67108864, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01000, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04936, EN.Certificate.DegreeTransfer.P001.m0637), (EN.Certificate.SharedKeys.v05409, EN.Certificate.DegreeTransfer.P001.m0613), (EN.Certificate.SharedKeys.v05968, EN.Certificate.DegreeTransfer.P001.m0627), (EN.Certificate.SharedKeys.v06256, EN.Certificate.DegreeTransfer.P001.m0614), (EN.Certificate.SharedKeys.v07011, EN.Certificate.DegreeTransfer.P001.m0634), (EN.Certificate.SharedKeys.v08227, EN.Certificate.DegreeTransfer.P001.m0615), (EN.Certificate.SharedKeys.v08538, EN.Certificate.DegreeTransfer.P001.m0628), (EN.Certificate.SharedKeys.v08712, EN.Certificate.DegreeTransfer.P001.m0616), (EN.Certificate.SharedKeys.v09492, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

def row12 : WeightedRow := ⟨mkRat (-82249) 1048576, #[(⟨5, 58, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 692, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00998, EN.Certificate.DegreeTransfer.P001.m0608), (EN.Certificate.SharedKeys.v04986, EN.Certificate.DegreeTransfer.P001.m0639), (EN.Certificate.SharedKeys.v06051, EN.Certificate.DegreeTransfer.P001.m0617), (EN.Certificate.SharedKeys.v05478, EN.Certificate.DegreeTransfer.P001.m0629), (EN.Certificate.SharedKeys.v06382, EN.Certificate.DegreeTransfer.P001.m0618), (EN.Certificate.SharedKeys.v07037, EN.Certificate.DegreeTransfer.P001.m0635), (EN.Certificate.SharedKeys.v08616, EN.Certificate.DegreeTransfer.P001.m0619), (EN.Certificate.SharedKeys.v08313, EN.Certificate.DegreeTransfer.P001.m0630), (EN.Certificate.SharedKeys.v08887, EN.Certificate.DegreeTransfer.P001.m0620), (EN.Certificate.SharedKeys.v09492, EN.Certificate.DegreeTransfer.P001.m0638), (EN.Certificate.SharedKeys.v09534, EN.Certificate.DegreeTransfer.P001.m0621), (EN.Certificate.SharedKeys.v09600, EN.Certificate.DegreeTransfer.P001.m0631), (EN.Certificate.SharedKeys.v09706, EN.Certificate.DegreeTransfer.P001.m0622), (EN.Certificate.SharedKeys.v09758, EN.Certificate.DegreeTransfer.P001.m0636), (EN.Certificate.SharedKeys.v09981, EN.Certificate.DegreeTransfer.P001.m0623), (EN.Certificate.SharedKeys.v10030, EN.Certificate.DegreeTransfer.P001.m0632), (EN.Certificate.SharedKeys.v10178, EN.Certificate.DegreeTransfer.P001.m0624)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

def row13 : WeightedRow := ⟨mkRat (-13642501) 67108864, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00057, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00141, EN.Certificate.DegreeTransfer.P001.m0448), (EN.Certificate.SharedKeys.v00329, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00338, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

def row14 : WeightedRow := ⟨mkRat (-7297) 262144, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00049, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00190, EN.Certificate.DegreeTransfer.P001.m0450), (EN.Certificate.SharedKeys.v00338, EN.Certificate.DegreeTransfer.P001.m0449), (EN.Certificate.SharedKeys.v00490, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

def row15 : WeightedRow := ⟨mkRat (205) 32768, #[(⟨3, 3, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 3, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00052, EN.Certificate.DegreeTransfer.P001.m0442), (EN.Certificate.SharedKeys.v00181, EN.Certificate.DegreeTransfer.P001.m0444), (EN.Certificate.SharedKeys.v00329, EN.Certificate.DegreeTransfer.P001.m0445), (EN.Certificate.SharedKeys.v00490, EN.Certificate.DegreeTransfer.P001.m0446), (EN.Certificate.SharedKeys.v00611, EN.Certificate.DegreeTransfer.P001.m0447)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows00368
end
