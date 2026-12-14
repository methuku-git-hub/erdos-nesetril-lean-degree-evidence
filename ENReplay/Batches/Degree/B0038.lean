module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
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
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-384519) 33554432, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00991, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04054, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04202, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04623, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04687, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05670, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06808, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05670, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P001.m0575), (EN.Certificate.SharedKeys.v06808, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07864, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08135, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08225, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-147145) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00992, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04053, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04201, EN.Certificate.DegreeTransfer.P001.m0539), (EN.Certificate.SharedKeys.v04623, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04687, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05667, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05811, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06808, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05667, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05811, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06808, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07863, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08135, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08225, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00989 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-295017) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00990, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04849, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04897, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05667, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05811, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05670, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05814, EN.Certificate.DegreeTransfer.P001.m0574), (EN.Certificate.SharedKeys.v06808, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v07008, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07294, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07404, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07863, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v08063, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07864, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v08064, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08135, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08225, EN.Certificate.DegreeTransfer.P001.m0553)]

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-295017) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-906425) 67108864, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04055, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15988, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16061, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16327, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16503, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16613, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17714, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17845, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16767, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18190, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18275, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16767, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18190, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18275, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19411, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20411, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1689), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1621003) 67108864, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04054, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16025, EN.Certificate.DegreeTransfer.P005.m1676), (EN.Certificate.SharedKeys.v16061, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16456, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16503, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16547, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16613, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17813, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17845, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16924, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18502, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18672, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16924, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18502, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18672, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18999, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20382, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20411, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20434, EN.Certificate.DegreeTransfer.P005.m1690), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1689), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (62713) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04053, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16240, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16327, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16456, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16503, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17691, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17714, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17813, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17845, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18109, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18190, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18502, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19140, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18109, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18190, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18502, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19140, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20061, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20382, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20411, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20499, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-66489) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04052, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16303, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16373, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16547, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16613, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17691, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17714, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17813, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17845, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18246, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18275, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18672, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19140, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18246, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18275, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18672, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19140, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20165, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20434, EN.Certificate.DegreeTransfer.P005.m1690), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1689), (EN.Certificate.SharedKeys.v20499, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04050 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8405) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04051, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16716, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16767, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16924, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v17008, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18109, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18190, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18502, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18602, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18246, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18275, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18672, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18707, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19140, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19195, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19657, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19723, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18944, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19411, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18999, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19481, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20061, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20100, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20382, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20411, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20165, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20204, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20434, EN.Certificate.DegreeTransfer.P005.m1690), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1689), (EN.Certificate.SharedKeys.v20499, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20547, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20595, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20653, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-8405) 33554432, #[(⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4960501) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00337, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01197, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01571, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02074, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02313, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02655, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02952, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03131, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03377, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-222411) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00353, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00913, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01488, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01571, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02313, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02438, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02821, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02952, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03377, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (90967) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00343, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01150, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01488, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02074, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02313, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02567, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02821, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03131, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03377, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00335 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-292849) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00336, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01869, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02438, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02567, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02821, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02655, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02952, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03131, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03377, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-499111) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01197, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04061, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04290, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05380, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05923, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06116, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06520, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08724, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08980, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v05657, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06626, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08451, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09061, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09719, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10257, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10717, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10902, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1562913) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01202, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04009, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04290, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05281, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05923, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05593, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06520, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08402, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08980, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v06181, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06626, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08851, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09061, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09676, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10257, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10667, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10902, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-162783) 33554432, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01196, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04918, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05281, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05380, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05923, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08242, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08402, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08724, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08980, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v08307, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08851, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08451, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09061, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10384, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10667, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10717, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10902, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1111037) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01194, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05191, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06181, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05657, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06626, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08307, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08851, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08451, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09061, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09546, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09676, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09719, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10257, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10384, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10667, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10717, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10902, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01193 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2455757) 67108864, #[(⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01195, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05119, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05593, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06116, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06520, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08242, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08402, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08724, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08980, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v09546, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09676, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09719, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10257, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10384, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10667, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10717, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10902, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-14889) 1048576, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04061, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15989, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16063, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16328, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16505, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16371, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16611, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17715, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17846, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16768, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18191, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18272, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16768, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18191, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18272, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19412, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20412, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20462, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-427409) 67108864, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04060, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16026, EN.Certificate.DegreeTransfer.P005.m1676), (EN.Certificate.SharedKeys.v16063, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16458, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16505, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16545, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16611, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17814, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17846, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16925, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18503, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18669, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16925, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18503, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18669, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20383, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20412, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20435, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20462, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (165415) 16777216, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04059, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16241, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16328, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16458, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16505, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17692, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17715, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17814, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17846, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18110, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18191, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18503, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19141, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18110, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18191, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18503, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19141, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20062, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20383, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20412, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (702589) 67108864, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04058, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16300, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16371, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16545, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16611, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17692, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17715, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17814, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17846, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18243, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18272, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18669, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19141, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18243, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18272, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18669, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19141, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20164, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20435, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20462, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04056 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-330509) 16777216, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04057, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16717, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16768, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16925, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v17009, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18110, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18191, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18503, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18603, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18243, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18272, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18669, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18704, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19141, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19196, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19658, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19724, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18945, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19412, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19000, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19482, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20062, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20101, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20383, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20412, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20164, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20203, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20435, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20462, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20500, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20548, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20596, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20654, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-330509) 16777216, #[(⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-203251) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00407, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01252, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01630, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02158, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02366, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02634, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02938, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03223, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03469, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-287143) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00416, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00950, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01625, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01630, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02366, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02425, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02926, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02938, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03469, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-837685) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00410, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01247, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01625, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02158, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02366, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02622, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02926, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03223, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03469, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00405 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-281589) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00406, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01837, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02425, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02622, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02926, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02634, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02938, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03223, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03469, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1972345) 67108864, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01252, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04067, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04312, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05952, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06141, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06555, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08766, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09006, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v05650, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06619, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08471, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09081, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09712, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10252, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10724, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10921, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2616621) 67108864, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01257, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04028, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04312, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05344, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05952, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05621, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06555, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08422, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v09006, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v06168, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06619, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08872, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09081, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09671, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10252, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10688, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10921, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (477635) 16777216, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01251, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04929, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05344, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05394, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05952, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08277, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08422, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08766, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09006, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v08319, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08872, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08471, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09081, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10403, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10688, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10724, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10921, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1426385) 67108864, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01249, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05177, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06168, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05650, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06619, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08319, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08872, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08471, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09081, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09539, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09671, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09712, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10252, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10403, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10688, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10724, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10921, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01248 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2072153) 33554432, #[(⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01250, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05147, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05621, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06141, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06555, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08277, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08422, EN.Certificate.DegreeTransfer.P005.m1688), (EN.Certificate.SharedKeys.v08766, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v09006, EN.Certificate.DegreeTransfer.P005.m1687), (EN.Certificate.SharedKeys.v09539, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09671, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09712, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10252, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10403, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10688, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10724, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10921, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2483971) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04067, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15990, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16064, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16507, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16370, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16610, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17718, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17849, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16770, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18194, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18271, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16770, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18194, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18271, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19417, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20413, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1210327) 33554432, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04066, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16029, EN.Certificate.DegreeTransfer.P005.m1676), (EN.Certificate.SharedKeys.v16064, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16463, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16507, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16543, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16610, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17817, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17849, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16929, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18506, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18668, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16929, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18506, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18668, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19004, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20384, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20413, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20434, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1198101) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04065, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16242, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16330, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16463, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16507, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17694, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17718, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17817, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17849, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18113, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18194, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18506, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19142, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18113, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18194, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18506, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19142, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20063, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20384, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20413, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20501, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (107447) 4194304, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04064, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16298, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16370, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16543, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16610, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17694, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17718, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17817, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17849, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18242, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18271, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18668, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19142, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18242, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18271, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18668, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19142, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20163, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20434, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20501, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04062 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2458987) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04063, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16719, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16770, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16929, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v17011, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18113, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18194, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18506, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18606, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18242, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18271, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18668, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18703, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19142, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19197, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19659, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19725, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18949, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19417, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19004, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19487, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20063, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20102, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20384, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20413, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20163, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20202, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20434, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20461, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20501, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20549, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20597, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20655, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (2458987) 67108864, #[(⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (198373) 8388608, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00479, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02563, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01709, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03109, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03233, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (104817) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00478, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01423, EN.Certificate.DegreeTransfer.P002.m0704), (EN.Certificate.SharedKeys.v02625, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03220, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v01709, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03109, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03233, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1486743) 33554432, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00488, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01281, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01700, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02563, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02625, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03220, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03109, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00477 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-8489167) 67108864, #[(⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00484, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01418, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01700, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02640, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03098, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02777, EN.Certificate.DegreeTransfer.P002.m0706), (EN.Certificate.SharedKeys.v03220, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03233, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03608, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1280051) 67108864, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01292, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06715, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07251, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09861, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09910, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2739853) 33554432, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01291, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04215, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04323, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06715, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09093, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10280, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1837339) 67108864, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01290, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04993, EN.Certificate.DegreeTransfer.P002.m0751), (EN.Certificate.SharedKeys.v05496, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06213, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06661, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07410, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09093, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09746, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09861, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10280, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10932, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1532215) 33554432, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01289, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v05018, EN.Certificate.DegreeTransfer.P002.m0739), (EN.Certificate.SharedKeys.v05545, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06262, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06715, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v07410, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08343, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09093, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09223, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09764, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09910, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10932, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01287 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1120619) 16777216, #[(⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01288, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07043, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07251, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07600, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07787, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09746, EN.Certificate.DegreeTransfer.P002.m0737), (EN.Certificate.SharedKeys.v09861, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10280, EN.Certificate.DegreeTransfer.P002.m0732), (EN.Certificate.SharedKeys.v10480, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09764, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09910, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10313, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10536, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10932, EN.Certificate.DegreeTransfer.P002.m0738), (EN.Certificate.SharedKeys.v11001, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11201, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11426, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1723083) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 254, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04073, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v15991, EN.Certificate.DegreeTransfer.P005.m1691), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16624, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v16821, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v16821, EN.Certificate.DegreeTransfer.P005.m1707), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19909, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19958, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20244, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20251, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20519, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20675, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20747, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1936033) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 510, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04072, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16032, EN.Certificate.DegreeTransfer.P005.m1723), (EN.Certificate.SharedKeys.v16065, EN.Certificate.DegreeTransfer.P005.m1692), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16624, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17851, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18709, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P005.m1731), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P005.m1708), (EN.Certificate.SharedKeys.v18709, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v19940, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19958, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20463, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20519, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20710, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20747, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2964403) 33554432, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2421, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04071, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16260, EN.Certificate.DegreeTransfer.P005.m1739), (EN.Certificate.SharedKeys.v16347, EN.Certificate.DegreeTransfer.P005.m1693), (EN.Certificate.SharedKeys.v16550, EN.Certificate.DegreeTransfer.P005.m1724), (EN.Certificate.SharedKeys.v16616, EN.Certificate.DegreeTransfer.P005.m1694), (EN.Certificate.SharedKeys.v17667, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17851, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18277, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18709, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18277, EN.Certificate.DegreeTransfer.P005.m1743), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1709), (EN.Certificate.SharedKeys.v18709, EN.Certificate.DegreeTransfer.P005.m1732), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1710), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20205, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20244, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20463, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20656, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20675, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20710, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20747, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-707345) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2421, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6579, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04070, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v16266, EN.Certificate.DegreeTransfer.P005.m1747), (EN.Certificate.SharedKeys.v16354, EN.Certificate.DegreeTransfer.P005.m1695), (EN.Certificate.SharedKeys.v16557, EN.Certificate.DegreeTransfer.P005.m1725), (EN.Certificate.SharedKeys.v16624, EN.Certificate.DegreeTransfer.P005.m1696), (EN.Certificate.SharedKeys.v17667, EN.Certificate.DegreeTransfer.P005.m1740), (EN.Certificate.SharedKeys.v17698, EN.Certificate.DegreeTransfer.P005.m1697), (EN.Certificate.SharedKeys.v17851, EN.Certificate.DegreeTransfer.P005.m1726), (EN.Certificate.SharedKeys.v17873, EN.Certificate.DegreeTransfer.P005.m1698), (EN.Certificate.SharedKeys.v18282, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v18282, EN.Certificate.DegreeTransfer.P005.m1749), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1711), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1733), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1712), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P005.m1744), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1713), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1734), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1714), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20251, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20519, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20656, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20675, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20710, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20747, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04068 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-248727) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04069, EN.Certificate.DegreeTransfer.P005.m1751), (EN.Certificate.SharedKeys.v16778, EN.Certificate.DegreeTransfer.P005.m1752), (EN.Certificate.SharedKeys.v16821, EN.Certificate.DegreeTransfer.P005.m1699), (EN.Certificate.SharedKeys.v17117, EN.Certificate.DegreeTransfer.P005.m1727), (EN.Certificate.SharedKeys.v17179, EN.Certificate.DegreeTransfer.P005.m1700), (EN.Certificate.SharedKeys.v18277, EN.Certificate.DegreeTransfer.P005.m1741), (EN.Certificate.SharedKeys.v18307, EN.Certificate.DegreeTransfer.P005.m1701), (EN.Certificate.SharedKeys.v18709, EN.Certificate.DegreeTransfer.P005.m1728), (EN.Certificate.SharedKeys.v18746, EN.Certificate.DegreeTransfer.P005.m1702), (EN.Certificate.SharedKeys.v18282, EN.Certificate.DegreeTransfer.P005.m1748), (EN.Certificate.SharedKeys.v18315, EN.Certificate.DegreeTransfer.P005.m1703), (EN.Certificate.SharedKeys.v18715, EN.Certificate.DegreeTransfer.P005.m1729), (EN.Certificate.SharedKeys.v18755, EN.Certificate.DegreeTransfer.P005.m1704), (EN.Certificate.SharedKeys.v19198, EN.Certificate.DegreeTransfer.P005.m1742), (EN.Certificate.SharedKeys.v19232, EN.Certificate.DegreeTransfer.P005.m1705), (EN.Certificate.SharedKeys.v19726, EN.Certificate.DegreeTransfer.P005.m1730), (EN.Certificate.SharedKeys.v19768, EN.Certificate.DegreeTransfer.P005.m1706), (EN.Certificate.SharedKeys.v19895, EN.Certificate.DegreeTransfer.P005.m1753), (EN.Certificate.SharedKeys.v19909, EN.Certificate.DegreeTransfer.P005.m1715), (EN.Certificate.SharedKeys.v19940, EN.Certificate.DegreeTransfer.P005.m1735), (EN.Certificate.SharedKeys.v19958, EN.Certificate.DegreeTransfer.P005.m1716), (EN.Certificate.SharedKeys.v20205, EN.Certificate.DegreeTransfer.P005.m1745), (EN.Certificate.SharedKeys.v20244, EN.Certificate.DegreeTransfer.P005.m1717), (EN.Certificate.SharedKeys.v20463, EN.Certificate.DegreeTransfer.P005.m1736), (EN.Certificate.SharedKeys.v20511, EN.Certificate.DegreeTransfer.P005.m1718), (EN.Certificate.SharedKeys.v20212, EN.Certificate.DegreeTransfer.P005.m1750), (EN.Certificate.SharedKeys.v20251, EN.Certificate.DegreeTransfer.P005.m1719), (EN.Certificate.SharedKeys.v20471, EN.Certificate.DegreeTransfer.P005.m1737), (EN.Certificate.SharedKeys.v20519, EN.Certificate.DegreeTransfer.P005.m1720), (EN.Certificate.SharedKeys.v20656, EN.Certificate.DegreeTransfer.P005.m1746), (EN.Certificate.SharedKeys.v20675, EN.Certificate.DegreeTransfer.P005.m1721), (EN.Certificate.SharedKeys.v20710, EN.Certificate.DegreeTransfer.P005.m1738), (EN.Certificate.SharedKeys.v20747, EN.Certificate.DegreeTransfer.P005.m1722)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-248727) 67108864, #[(⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2874, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6908, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7164, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7741, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1167239) 16777216, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00512, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01308, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v01725, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02585, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02585, EN.Certificate.DegreeTransfer.P002.m0705), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03156, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03626, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3772365) 67108864, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00511, EN.Certificate.DegreeTransfer.P002.m0695), (EN.Certificate.SharedKeys.v01440, EN.Certificate.DegreeTransfer.P002.m0710), (EN.Certificate.SharedKeys.v01725, EN.Certificate.DegreeTransfer.P002.m0709), (EN.Certificate.SharedKeys.v02701, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v02701, EN.Certificate.DegreeTransfer.P002.m0742), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P002.m0707), (EN.Certificate.SharedKeys.v03236, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03626, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00509 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2142487) 67108864, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00510, EN.Certificate.DegreeTransfer.P002.m0743), (EN.Certificate.SharedKeys.v01339, EN.Certificate.DegreeTransfer.P002.m0696), (EN.Certificate.SharedKeys.v02585, EN.Certificate.DegreeTransfer.P002.m0697), (EN.Certificate.SharedKeys.v02701, EN.Certificate.DegreeTransfer.P002.m0698), (EN.Certificate.SharedKeys.v03146, EN.Certificate.DegreeTransfer.P002.m0699), (EN.Certificate.SharedKeys.v01732, EN.Certificate.DegreeTransfer.P002.m0700), (EN.Certificate.SharedKeys.v03156, EN.Certificate.DegreeTransfer.P002.m0701), (EN.Certificate.SharedKeys.v03236, EN.Certificate.DegreeTransfer.P002.m0702), (EN.Certificate.SharedKeys.v03626, EN.Certificate.DegreeTransfer.P002.m0703)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2142487) 67108864, #[(⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 6, #[0, 2, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-162609) 33554432, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01308, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04078, EN.Certificate.DegreeTransfer.P002.m0711), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v05503, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v05503, EN.Certificate.DegreeTransfer.P002.m0715), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v08349, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09229, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07256, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11007, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11432, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-95051) 2097152, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01307, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v04221, EN.Certificate.DegreeTransfer.P002.m0727), (EN.Certificate.SharedKeys.v04329, EN.Certificate.DegreeTransfer.P002.m0712), (EN.Certificate.SharedKeys.v06220, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v06220, EN.Certificate.DegreeTransfer.P002.m0729), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P002.m0716), (EN.Certificate.SharedKeys.v09098, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09229, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v11207, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11432, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (757289) 67108864, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01306, EN.Certificate.DegreeTransfer.P002.m0745), (EN.Certificate.SharedKeys.v05000, EN.Certificate.DegreeTransfer.P002.m0735), (EN.Certificate.SharedKeys.v05503, EN.Certificate.DegreeTransfer.P002.m0713), (EN.Certificate.SharedKeys.v06220, EN.Certificate.DegreeTransfer.P002.m0728), (EN.Certificate.SharedKeys.v06674, EN.Certificate.DegreeTransfer.P002.m0714), (EN.Certificate.SharedKeys.v07423, EN.Certificate.DegreeTransfer.P002.m0736), (EN.Certificate.SharedKeys.v08349, EN.Certificate.DegreeTransfer.P002.m0717), (EN.Certificate.SharedKeys.v09098, EN.Certificate.DegreeTransfer.P002.m0730), (EN.Certificate.SharedKeys.v09229, EN.Certificate.DegreeTransfer.P002.m0718), (EN.Certificate.SharedKeys.v09753, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v10938, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11007, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11207, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11432, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (757289) 67108864, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01304 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4258139) 33554432, #[(⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 62, 1, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01305, EN.Certificate.DegreeTransfer.P002.m0708), (EN.Certificate.SharedKeys.v07049, EN.Certificate.DegreeTransfer.P002.m0741), (EN.Certificate.SharedKeys.v07256, EN.Certificate.DegreeTransfer.P002.m0719), (EN.Certificate.SharedKeys.v07606, EN.Certificate.DegreeTransfer.P002.m0731), (EN.Certificate.SharedKeys.v07793, EN.Certificate.DegreeTransfer.P002.m0720), (EN.Certificate.SharedKeys.v09753, EN.Certificate.DegreeTransfer.P002.m0746), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0721), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0744), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0722), (EN.Certificate.SharedKeys.v09753, EN.Certificate.DegreeTransfer.P002.m0740), (EN.Certificate.SharedKeys.v09868, EN.Certificate.DegreeTransfer.P002.m0723), (EN.Certificate.SharedKeys.v10287, EN.Certificate.DegreeTransfer.P002.m0733), (EN.Certificate.SharedKeys.v10487, EN.Certificate.DegreeTransfer.P002.m0724), (EN.Certificate.SharedKeys.v10938, EN.Certificate.DegreeTransfer.P002.m0747), (EN.Certificate.SharedKeys.v11007, EN.Certificate.DegreeTransfer.P002.m0725), (EN.Certificate.SharedKeys.v11207, EN.Certificate.DegreeTransfer.P002.m0734), (EN.Certificate.SharedKeys.v11432, EN.Certificate.DegreeTransfer.P002.m0726)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02480
end
