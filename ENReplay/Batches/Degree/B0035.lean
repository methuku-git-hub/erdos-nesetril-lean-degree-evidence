module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import ENReplay.Keys.P001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-214837) 16777216, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 958, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00934, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04014, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04171, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04582, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04662, EN.Certificate.DegreeTransfer.P001.m0541), (EN.Certificate.SharedKeys.v05604, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05776, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06707, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05604, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05776, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06707, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07777, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07977, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08104, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08194, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00932 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (16357) 67108864, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00933, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04813, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04878, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05530, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05731, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05604, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05776, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06707, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06907, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07243, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07353, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07746, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07946, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07777, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07977, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08104, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08194, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (16357) 67108864, #[(⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1105609) 67108864, #[(⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03991, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15978, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16049, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16308, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16488, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16352, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16585, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17702, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17828, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16748, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18160, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18258, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16748, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18160, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18258, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19405, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19468, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20077, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20397, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20180, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20448, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20537, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20643, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-708539) 33554432, #[(⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03990, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16023, EN.Certificate.DegreeTransfer.P005.m1676), (EN.Certificate.SharedKeys.v16049, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16440, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16488, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16531, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16585, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17790, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17828, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16914, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18472, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18639, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16914, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18472, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18639, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18988, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19468, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20368, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20397, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20421, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20448, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20585, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20643, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1216363) 67108864, #[(⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03989, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16233, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16308, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16440, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16488, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17682, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17702, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17790, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17828, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18087, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18160, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18472, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19105, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18087, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18160, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18472, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19105, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20038, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20077, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20368, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20397, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20489, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20537, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20585, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20643, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (109867) 16777216, #[(⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03988, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16287, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16352, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16531, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16585, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17682, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17702, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17790, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17828, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18221, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18258, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18639, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19105, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18221, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18258, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18639, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19105, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20141, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20180, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20421, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20448, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20489, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20537, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20585, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20643, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03986 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (950723) 67108864, #[(⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03987, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16698, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16748, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16914, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v16975, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18087, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18160, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18472, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18563, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18221, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18258, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18639, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18685, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19105, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19160, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19613, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19679, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18939, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19405, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18988, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19468, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20038, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20077, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20368, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20397, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20141, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20180, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20421, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20448, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20489, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20537, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20585, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20643, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row8 : WeightedRow := ⟨mkRat (950723) 67108864, #[(⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-271223) 67108864, #[(⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 3, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00347, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01155, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01493, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02079, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02318, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02579, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02833, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03135, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03381, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1778599) 67108864, #[(⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00357, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00918, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01493, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01566, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02318, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02443, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02833, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02947, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03381, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-745651) 33554432, #[(⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00346, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01192, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01566, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02079, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02318, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02643, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02947, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03135, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03381, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00344 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1444723) 67108864, #[(⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00345, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01873, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02443, EN.Certificate.DegreeTransfer.P001.m0577), (EN.Certificate.SharedKeys.v02579, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02833, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02643, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02947, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03135, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03381, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (256135) 16777216, #[(⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01155, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03997, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04270, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05899, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06085, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06429, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08675, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08933, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05524, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06444, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08377, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08955, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09644, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10231, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10654, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10888, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-224259) 67108864, #[(⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01160, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v03984, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04270, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05239, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05899, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05516, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06429, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08362, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08933, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06093, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06444, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08697, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08955, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09629, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10231, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10639, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10888, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (708645) 67108864, #[(⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01154, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04919, EN.Certificate.DegreeTransfer.P002.m0668), (EN.Certificate.SharedKeys.v05239, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05254, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05899, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08244, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08362, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08675, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08933, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08259, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08697, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08377, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08955, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10370, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10639, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10654, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10888, EN.Certificate.DegreeTransfer.P002.m0667)]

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

end EN.Certificate.ReplayDegreeRows.Rows02240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (720057) 67108864, #[(⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01152, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05093, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06093, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05524, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06444, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08259, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08697, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08377, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v08955, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09518, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09629, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09644, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10231, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10370, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10639, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10654, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10888, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01151 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1165533) 67108864, #[(⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01153, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05084, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05516, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06085, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06429, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08244, EN.Certificate.DegreeTransfer.P002.m0670), (EN.Certificate.SharedKeys.v08362, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08675, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08933, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09518, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09629, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09644, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10231, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10370, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10639, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10654, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10888, EN.Certificate.DegreeTransfer.P002.m0667)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-31411) 16777216, #[(⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03997, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15979, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16050, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16489, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16351, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16584, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17703, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17829, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16749, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18161, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18257, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16749, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18161, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18257, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19406, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19469, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20078, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20398, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20179, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20447, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20538, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20644, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-972097) 67108864, #[(⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03996, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16024, EN.Certificate.DegreeTransfer.P005.m1676), (EN.Certificate.SharedKeys.v16050, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16442, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16489, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16530, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16584, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17791, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17829, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16915, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18473, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18638, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16915, EN.Certificate.DegreeTransfer.P005.m1678), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18473, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18638, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v18989, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19469, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20369, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20398, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20420, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20447, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20586, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20644, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1430451) 67108864, #[(⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03995, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16234, EN.Certificate.DegreeTransfer.P005.m1660), (EN.Certificate.SharedKeys.v16309, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16442, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16489, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17683, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17703, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17791, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17829, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18088, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18161, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18473, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19106, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18088, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18161, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18473, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19106, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20039, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20078, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20369, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20398, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20490, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20538, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20586, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20644, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1105563) 67108864, #[(⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03994, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16285, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16351, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16530, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16584, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17683, EN.Certificate.DegreeTransfer.P005.m1661), (EN.Certificate.SharedKeys.v17703, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17791, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17829, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18220, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18257, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18638, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19106, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18220, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18257, EN.Certificate.DegreeTransfer.P005.m1632), (EN.Certificate.SharedKeys.v18638, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1633), (EN.Certificate.SharedKeys.v19106, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20140, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20179, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20420, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20447, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20490, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20538, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20586, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20644, EN.Certificate.DegreeTransfer.P005.m1643)]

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
  DegreeReuse.fromVerified 4 ⟨123, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03992 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1373951) 67108864, #[(⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03993, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16699, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16749, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16915, EN.Certificate.DegreeTransfer.P005.m1677), (EN.Certificate.SharedKeys.v16976, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18088, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18161, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18473, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18564, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18220, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18257, EN.Certificate.DegreeTransfer.P005.m1624), (EN.Certificate.SharedKeys.v18638, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18684, EN.Certificate.DegreeTransfer.P005.m1625), (EN.Certificate.SharedKeys.v19106, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19161, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19614, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19680, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18940, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19406, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v18989, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19469, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20039, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20078, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20369, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20398, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20140, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20179, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20420, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20447, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20490, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20538, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20586, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20644, EN.Certificate.DegreeTransfer.P005.m1643)]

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

noncomputable def row7 : WeightedRow := ⟨mkRat (1373951) 67108864, #[(⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00079 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1020899) 67108864, #[(⟨3, 7, 0, 0, #[0, 2, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 3, 1]⟩, -1), (⟨4, 15, 0, 0, #[2, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00082, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00301, EN.Certificate.DegreeTransfer.P001.m0477), (EN.Certificate.SharedKeys.v00535, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00608, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00688, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00079 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-250531) 8388608, #[(⟨3, 7, 0, 0, #[0, 2, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[2, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00080, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00464, EN.Certificate.DegreeTransfer.P001.m0483), (EN.Certificate.SharedKeys.v00590, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00608, EN.Certificate.DegreeTransfer.P001.m0479), (EN.Certificate.SharedKeys.v00688, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00079 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-19343) 33554432, #[(⟨3, 7, 0, 0, #[0, 2, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00088, EN.Certificate.DegreeTransfer.P001.m0443), (EN.Certificate.SharedKeys.v00287, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00535, EN.Certificate.DegreeTransfer.P001.m0604), (EN.Certificate.SharedKeys.v00590, EN.Certificate.DegreeTransfer.P001.m0482), (EN.Certificate.SharedKeys.v00688, EN.Certificate.DegreeTransfer.P001.m0602)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-28879) 16777216, #[(⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 3, 0]⟩, -1), (⟨5, 59, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00455, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01182, EN.Certificate.DegreeTransfer.P001.m0580), (EN.Certificate.SharedKeys.v01671, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02211, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02397, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03267, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03513, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1568617) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 2, 0]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00464, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00991, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01666, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v01671, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02397, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02495, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03513, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (403455) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00458, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01171, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01666, EN.Certificate.DegreeTransfer.P001.m0524), (EN.Certificate.SharedKeys.v02211, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02397, EN.Certificate.DegreeTransfer.P001.m0526), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03267, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03513, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00453 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-384827) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00454, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v02017, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02495, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02719, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v03057, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02737, EN.Certificate.DegreeTransfer.P001.m0581), (EN.Certificate.SharedKeys.v03069, EN.Certificate.DegreeTransfer.P001.m0570), (EN.Certificate.SharedKeys.v03267, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03513, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-438887) 67108864, #[(⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00301, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00889, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01459, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01539, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02289, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02432, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02801, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02942, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03352, EN.Certificate.DegreeTransfer.P001.m0530)]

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

end EN.Certificate.ReplayDegreeRows.Rows02256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-34871) 8388608, #[(⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00294, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01181, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01539, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02046, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02289, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02736, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02942, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03106, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03352, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-234943) 16777216, #[(⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00297, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01117, EN.Certificate.DegreeTransfer.P001.m0531), (EN.Certificate.SharedKeys.v01459, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02046, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02289, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02560, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02801, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03106, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03352, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00292 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-210635) 33554432, #[(⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00293, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01966, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02432, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02560, EN.Certificate.DegreeTransfer.P001.m0533), (EN.Certificate.SharedKeys.v02801, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02736, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02942, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03106, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03352, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-499573) 33554432, #[(⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01182, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04003, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04278, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05268, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05911, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08397, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08975, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06193, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06639, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08843, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09053, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09672, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (269941) 33554432, #[(⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01181, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04054, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04278, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05372, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05911, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06111, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08975, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05670, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06639, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08443, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09053, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-305181) 33554432, #[(⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01180, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04908, EN.Certificate.DegreeTransfer.P002.m0690), (EN.Certificate.SharedKeys.v05268, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05372, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05911, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08397, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08975, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08299, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08843, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08443, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09053, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10378, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1109465) 33554432, #[(⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01179, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05114, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05587, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06111, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06514, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08233, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08397, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08718, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08975, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09580, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09672, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10378, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01177 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (439999) 67108864, #[(⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01178, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05210, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06193, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05670, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06639, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08299, EN.Certificate.DegreeTransfer.P002.m0691), (EN.Certificate.SharedKeys.v08843, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08443, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09053, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09580, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09672, EN.Certificate.DegreeTransfer.P002.m0686), (EN.Certificate.SharedKeys.v09737, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10253, EN.Certificate.DegreeTransfer.P002.m0687), (EN.Certificate.SharedKeys.v10378, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10661, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10709, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10896, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-192415) 16777216, #[(⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00889, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03836, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04129, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04154, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04644, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v04854, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05688, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04854, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05688, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07327, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07913, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07952, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08159, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2162909) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00882, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04002, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04154, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04563, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04644, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05586, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06658, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05586, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06658, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07752, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07952, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08069, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08159, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (312853) 67108864, #[(⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00885, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03970, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04129, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04563, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04644, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05492, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05688, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06658, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05492, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05688, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06658, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07713, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07913, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08069, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08159, EN.Certificate.DegreeTransfer.P001.m0553)]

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
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00880 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (31313) 8388608, #[(⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00881, EN.Certificate.DegreeTransfer.P001.m0566), (EN.Certificate.SharedKeys.v04785, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04854, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05492, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05688, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05586, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05744, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06658, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06858, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07217, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07327, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07713, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07913, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07752, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07952, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08069, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08159, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (31313) 8388608, #[(⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1148507) 67108864, #[(⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 251, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04003, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v15980, EN.Certificate.DegreeTransfer.P005.m1612), (EN.Certificate.SharedKeys.v16051, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16311, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16491, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17706, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17832, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16758, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18172, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16758, EN.Certificate.DegreeTransfer.P005.m1628), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18172, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19431, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19501, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20079, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20399, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20181, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20539, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20645, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_123_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-216397) 16777216, #[(⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7091, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04002, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16025, EN.Certificate.DegreeTransfer.P005.m1644), (EN.Certificate.SharedKeys.v16051, EN.Certificate.DegreeTransfer.P005.m1613), (EN.Certificate.SharedKeys.v16444, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16491, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v16533, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17832, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v16924, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18476, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v16924, EN.Certificate.DegreeTransfer.P005.m1652), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P005.m1629), (EN.Certificate.SharedKeys.v18476, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v19013, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19501, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20370, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20399, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20645, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_123_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-185849) 33554432, #[(⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2419, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04001, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16230, EN.Certificate.DegreeTransfer.P005.m1685), (EN.Certificate.SharedKeys.v16311, EN.Certificate.DegreeTransfer.P005.m1614), (EN.Certificate.SharedKeys.v16444, EN.Certificate.DegreeTransfer.P005.m1645), (EN.Certificate.SharedKeys.v16491, EN.Certificate.DegreeTransfer.P005.m1615), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17706, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17832, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18091, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18172, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18476, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18091, EN.Certificate.DegreeTransfer.P005.m1664), (EN.Certificate.SharedKeys.v18172, EN.Certificate.DegreeTransfer.P005.m1630), (EN.Certificate.SharedKeys.v18476, EN.Certificate.DegreeTransfer.P005.m1653), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1631), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20040, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20079, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20370, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20399, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20491, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20539, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20645, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_123_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-76081) 8388608, #[(⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2429, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6581, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6583, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04000, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v16288, EN.Certificate.DegreeTransfer.P005.m1668), (EN.Certificate.SharedKeys.v16360, EN.Certificate.DegreeTransfer.P005.m1616), (EN.Certificate.SharedKeys.v16533, EN.Certificate.DegreeTransfer.P005.m1646), (EN.Certificate.SharedKeys.v16594, EN.Certificate.DegreeTransfer.P005.m1617), (EN.Certificate.SharedKeys.v17679, EN.Certificate.DegreeTransfer.P005.m1686), (EN.Certificate.SharedKeys.v17706, EN.Certificate.DegreeTransfer.P005.m1618), (EN.Certificate.SharedKeys.v17794, EN.Certificate.DegreeTransfer.P005.m1647), (EN.Certificate.SharedKeys.v17832, EN.Certificate.DegreeTransfer.P005.m1619), (EN.Certificate.SharedKeys.v18231, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18231, EN.Certificate.DegreeTransfer.P005.m1670), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1683), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P005.m1654), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1684), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1665), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1634), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1655), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1635), (EN.Certificate.SharedKeys.v20142, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20181, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20491, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20539, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20645, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_123_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨123, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03998 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (282267) 67108864, #[(⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03999, EN.Certificate.DegreeTransfer.P005.m1672), (EN.Certificate.SharedKeys.v16707, EN.Certificate.DegreeTransfer.P005.m1673), (EN.Certificate.SharedKeys.v16758, EN.Certificate.DegreeTransfer.P005.m1620), (EN.Certificate.SharedKeys.v16924, EN.Certificate.DegreeTransfer.P005.m1648), (EN.Certificate.SharedKeys.v16993, EN.Certificate.DegreeTransfer.P005.m1621), (EN.Certificate.SharedKeys.v18091, EN.Certificate.DegreeTransfer.P005.m1662), (EN.Certificate.SharedKeys.v18172, EN.Certificate.DegreeTransfer.P005.m1622), (EN.Certificate.SharedKeys.v18476, EN.Certificate.DegreeTransfer.P005.m1649), (EN.Certificate.SharedKeys.v18576, EN.Certificate.DegreeTransfer.P005.m1623), (EN.Certificate.SharedKeys.v18231, EN.Certificate.DegreeTransfer.P005.m1669), (EN.Certificate.SharedKeys.v18261, EN.Certificate.DegreeTransfer.P005.m1681), (EN.Certificate.SharedKeys.v18650, EN.Certificate.DegreeTransfer.P005.m1650), (EN.Certificate.SharedKeys.v18688, EN.Certificate.DegreeTransfer.P005.m1682), (EN.Certificate.SharedKeys.v19107, EN.Certificate.DegreeTransfer.P005.m1663), (EN.Certificate.SharedKeys.v19162, EN.Certificate.DegreeTransfer.P005.m1626), (EN.Certificate.SharedKeys.v19615, EN.Certificate.DegreeTransfer.P005.m1651), (EN.Certificate.SharedKeys.v19681, EN.Certificate.DegreeTransfer.P005.m1627), (EN.Certificate.SharedKeys.v18958, EN.Certificate.DegreeTransfer.P005.m1674), (EN.Certificate.SharedKeys.v19431, EN.Certificate.DegreeTransfer.P005.m1636), (EN.Certificate.SharedKeys.v19013, EN.Certificate.DegreeTransfer.P005.m1656), (EN.Certificate.SharedKeys.v19501, EN.Certificate.DegreeTransfer.P005.m1637), (EN.Certificate.SharedKeys.v20040, EN.Certificate.DegreeTransfer.P005.m1666), (EN.Certificate.SharedKeys.v20079, EN.Certificate.DegreeTransfer.P005.m1638), (EN.Certificate.SharedKeys.v20370, EN.Certificate.DegreeTransfer.P005.m1657), (EN.Certificate.SharedKeys.v20399, EN.Certificate.DegreeTransfer.P005.m1639), (EN.Certificate.SharedKeys.v20142, EN.Certificate.DegreeTransfer.P005.m1671), (EN.Certificate.SharedKeys.v20181, EN.Certificate.DegreeTransfer.P005.m1640), (EN.Certificate.SharedKeys.v20422, EN.Certificate.DegreeTransfer.P005.m1658), (EN.Certificate.SharedKeys.v20449, EN.Certificate.DegreeTransfer.P005.m1641), (EN.Certificate.SharedKeys.v20491, EN.Certificate.DegreeTransfer.P005.m1667), (EN.Certificate.SharedKeys.v20539, EN.Certificate.DegreeTransfer.P005.m1642), (EN.Certificate.SharedKeys.v20587, EN.Certificate.DegreeTransfer.P005.m1659), (EN.Certificate.SharedKeys.v20645, EN.Certificate.DegreeTransfer.P005.m1643)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_123_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (282267) 67108864, #[(⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 2859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6829, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7094, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7091, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7867, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (68419) 8388608, #[(⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00360, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v00922, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v01496, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v01576, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02321, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02446, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02835, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02956, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03389, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-584909) 67108864, #[(⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00353, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01202, EN.Certificate.DegreeTransfer.P001.m0535), (EN.Certificate.SharedKeys.v01576, EN.Certificate.DegreeTransfer.P001.m0525), (EN.Certificate.SharedKeys.v02083, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02321, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02660, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02956, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03143, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03389, EN.Certificate.DegreeTransfer.P001.m0530)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-367493) 16777216, #[(⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00356, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01159, EN.Certificate.DegreeTransfer.P001.m0572), (EN.Certificate.SharedKeys.v01496, EN.Certificate.DegreeTransfer.P002.m0684), (EN.Certificate.SharedKeys.v02083, EN.Certificate.DegreeTransfer.P001.m0532), (EN.Certificate.SharedKeys.v02321, EN.Certificate.DegreeTransfer.P002.m0685), (EN.Certificate.SharedKeys.v02581, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02835, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v03143, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03389, EN.Certificate.DegreeTransfer.P001.m0530)]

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00351 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (26879) 16777216, #[(⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00352, EN.Certificate.DegreeTransfer.P001.m0481), (EN.Certificate.SharedKeys.v01876, EN.Certificate.DegreeTransfer.P001.m0537), (EN.Certificate.SharedKeys.v02446, EN.Certificate.DegreeTransfer.P001.m0527), (EN.Certificate.SharedKeys.v02581, EN.Certificate.DegreeTransfer.P001.m0573), (EN.Certificate.SharedKeys.v02835, EN.Certificate.DegreeTransfer.P001.m0528), (EN.Certificate.SharedKeys.v02660, EN.Certificate.DegreeTransfer.P001.m0536), (EN.Certificate.SharedKeys.v02956, EN.Certificate.DegreeTransfer.P001.m0529), (EN.Certificate.SharedKeys.v03143, EN.Certificate.DegreeTransfer.P001.m0534), (EN.Certificate.SharedKeys.v03389, EN.Certificate.DegreeTransfer.P001.m0530)]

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-269565) 33554432, #[(⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01203, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04010, EN.Certificate.DegreeTransfer.P002.m0652), (EN.Certificate.SharedKeys.v04291, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05282, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05924, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08403, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08981, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v06180, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v06625, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08850, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v09060, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09677, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v10258, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (2299) 1048576, #[(⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01202, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04060, EN.Certificate.DegreeTransfer.P002.m0681), (EN.Certificate.SharedKeys.v04291, EN.Certificate.DegreeTransfer.P002.m0653), (EN.Certificate.SharedKeys.v05379, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05924, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v06117, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08981, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v05656, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06625, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08450, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09060, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10258, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-162655) 4194304, #[(⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01201, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v04920, EN.Certificate.DegreeTransfer.P002.m0688), (EN.Certificate.SharedKeys.v05282, EN.Certificate.DegreeTransfer.P002.m0654), (EN.Certificate.SharedKeys.v05379, EN.Certificate.DegreeTransfer.P002.m0669), (EN.Certificate.SharedKeys.v05924, EN.Certificate.DegreeTransfer.P002.m0655), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08403, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08981, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v08306, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08850, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08450, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09060, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-589683) 33554432, #[(⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01200, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05121, EN.Certificate.DegreeTransfer.P002.m0676), (EN.Certificate.SharedKeys.v05594, EN.Certificate.DegreeTransfer.P002.m0656), (EN.Certificate.SharedKeys.v06117, EN.Certificate.DegreeTransfer.P002.m0677), (EN.Certificate.SharedKeys.v06521, EN.Certificate.DegreeTransfer.P002.m0657), (EN.Certificate.SharedKeys.v08245, EN.Certificate.DegreeTransfer.P002.m0689), (EN.Certificate.SharedKeys.v08403, EN.Certificate.DegreeTransfer.P002.m0658), (EN.Certificate.SharedKeys.v08725, EN.Certificate.DegreeTransfer.P002.m0671), (EN.Certificate.SharedKeys.v08981, EN.Certificate.DegreeTransfer.P002.m0659), (EN.Certificate.SharedKeys.v09547, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09677, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10258, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01198 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (668127) 67108864, #[(⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01199, EN.Certificate.DegreeTransfer.P002.m0680), (EN.Certificate.SharedKeys.v05189, EN.Certificate.DegreeTransfer.P002.m0683), (EN.Certificate.SharedKeys.v06180, EN.Certificate.DegreeTransfer.P002.m0660), (EN.Certificate.SharedKeys.v05656, EN.Certificate.DegreeTransfer.P002.m0682), (EN.Certificate.SharedKeys.v06625, EN.Certificate.DegreeTransfer.P002.m0661), (EN.Certificate.SharedKeys.v08306, EN.Certificate.DegreeTransfer.P002.m0672), (EN.Certificate.SharedKeys.v08850, EN.Certificate.DegreeTransfer.P002.m0662), (EN.Certificate.SharedKeys.v08450, EN.Certificate.DegreeTransfer.P002.m0673), (EN.Certificate.SharedKeys.v09060, EN.Certificate.DegreeTransfer.P002.m0663), (EN.Certificate.SharedKeys.v09547, EN.Certificate.DegreeTransfer.P002.m0678), (EN.Certificate.SharedKeys.v09677, EN.Certificate.DegreeTransfer.P002.m0664), (EN.Certificate.SharedKeys.v09718, EN.Certificate.DegreeTransfer.P002.m0679), (EN.Certificate.SharedKeys.v10258, EN.Certificate.DegreeTransfer.P002.m0665), (EN.Certificate.SharedKeys.v10385, EN.Certificate.DegreeTransfer.P002.m0674), (EN.Certificate.SharedKeys.v10668, EN.Certificate.DegreeTransfer.P002.m0666), (EN.Certificate.SharedKeys.v10716, EN.Certificate.DegreeTransfer.P002.m0675), (EN.Certificate.SharedKeys.v10903, EN.Certificate.DegreeTransfer.P002.m0667)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-626613) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00922, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03846, EN.Certificate.DegreeTransfer.P001.m0538), (EN.Certificate.SharedKeys.v04141, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04166, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04655, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v04860, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05700, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05750, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06871, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v04870, EN.Certificate.DegreeTransfer.P001.m0546), (EN.Certificate.SharedKeys.v05714, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v05756, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06878, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07339, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07926, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07959, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08171, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-477625) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00913, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04009, EN.Certificate.DegreeTransfer.P001.m0562), (EN.Certificate.SharedKeys.v04166, EN.Certificate.DegreeTransfer.P001.m0540), (EN.Certificate.SharedKeys.v04575, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04655, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05551, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05750, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06671, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06871, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05593, EN.Certificate.DegreeTransfer.P001.m0564), (EN.Certificate.SharedKeys.v05756, EN.Certificate.DegreeTransfer.P001.m0548), (EN.Certificate.SharedKeys.v06678, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06878, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07759, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07959, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08081, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08171, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-391) 8388608, #[(⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00917, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v03983, EN.Certificate.DegreeTransfer.P001.m0554), (EN.Certificate.SharedKeys.v04141, EN.Certificate.DegreeTransfer.P005.m1679), (EN.Certificate.SharedKeys.v04575, EN.Certificate.DegreeTransfer.P001.m0555), (EN.Certificate.SharedKeys.v04655, EN.Certificate.DegreeTransfer.P005.m1680), (EN.Certificate.SharedKeys.v05499, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05700, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v06671, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06871, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v05513, EN.Certificate.DegreeTransfer.P001.m0558), (EN.Certificate.SharedKeys.v05714, EN.Certificate.DegreeTransfer.P001.m0547), (EN.Certificate.SharedKeys.v06678, EN.Certificate.DegreeTransfer.P001.m0559), (EN.Certificate.SharedKeys.v06878, EN.Certificate.DegreeTransfer.P001.m0549), (EN.Certificate.SharedKeys.v07726, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07926, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v08081, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08171, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00910 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (918949) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00912, EN.Certificate.DegreeTransfer.P001.m0523), (EN.Certificate.SharedKeys.v04760, EN.Certificate.DegreeTransfer.P001.m0567), (EN.Certificate.SharedKeys.v04860, EN.Certificate.DegreeTransfer.P001.m0542), (EN.Certificate.SharedKeys.v05499, EN.Certificate.DegreeTransfer.P001.m0556), (EN.Certificate.SharedKeys.v05700, EN.Certificate.DegreeTransfer.P001.m0543), (EN.Certificate.SharedKeys.v05551, EN.Certificate.DegreeTransfer.P001.m0563), (EN.Certificate.SharedKeys.v05750, EN.Certificate.DegreeTransfer.P001.m0544), (EN.Certificate.SharedKeys.v06671, EN.Certificate.DegreeTransfer.P001.m0557), (EN.Certificate.SharedKeys.v06871, EN.Certificate.DegreeTransfer.P001.m0545), (EN.Certificate.SharedKeys.v07229, EN.Certificate.DegreeTransfer.P001.m0568), (EN.Certificate.SharedKeys.v07339, EN.Certificate.DegreeTransfer.P001.m0550), (EN.Certificate.SharedKeys.v07726, EN.Certificate.DegreeTransfer.P001.m0560), (EN.Certificate.SharedKeys.v07926, EN.Certificate.DegreeTransfer.P001.m0551), (EN.Certificate.SharedKeys.v07759, EN.Certificate.DegreeTransfer.P001.m0565), (EN.Certificate.SharedKeys.v07959, EN.Certificate.DegreeTransfer.P001.m0552), (EN.Certificate.SharedKeys.v08081, EN.Certificate.DegreeTransfer.P001.m0561), (EN.Certificate.SharedKeys.v08171, EN.Certificate.DegreeTransfer.P001.m0553)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02288
end
