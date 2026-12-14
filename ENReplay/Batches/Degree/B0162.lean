module
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10368
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781
public import ENReplay.Keys.P038
public import ENReplay.Keys.P055
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3072649) 33554432, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove0), (EN.Certificate.SharedKeys.v02271, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove1), (EN.Certificate.SharedKeys.v03010, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove2), (EN.Certificate.SharedKeys.v03010, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove3), (EN.Certificate.SharedKeys.v03483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove4), (EN.Certificate.SharedKeys.v03117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove5), (EN.Certificate.SharedKeys.v03567, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove6), (EN.Certificate.SharedKeys.v03567, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove7), (EN.Certificate.SharedKeys.v03731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7304063) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00639, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove0), (EN.Certificate.SharedKeys.v02052, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove9), (EN.Certificate.SharedKeys.v02864, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove10), (EN.Certificate.SharedKeys.v02864, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove11), (EN.Certificate.SharedKeys.v03394, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove12), (EN.Certificate.SharedKeys.v03117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove5), (EN.Certificate.SharedKeys.v03567, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove6), (EN.Certificate.SharedKeys.v03567, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove7), (EN.Certificate.SharedKeys.v03731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6520831) 67108864, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1780, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 2013, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02262, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove13), (EN.Certificate.SharedKeys.v08655, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove14), (EN.Certificate.SharedKeys.v12441, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove15), (EN.Certificate.SharedKeys.v09964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove16), (EN.Certificate.SharedKeys.v12719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove17), (EN.Certificate.SharedKeys.v09964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove18), (EN.Certificate.SharedKeys.v12719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove19), (EN.Certificate.SharedKeys.v11056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove20), (EN.Certificate.SharedKeys.v13451, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove21), (EN.Certificate.SharedKeys.v12757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove22), (EN.Certificate.SharedKeys.v13012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove23), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove24), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove25), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove26), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove27), (EN.Certificate.SharedKeys.v14046, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove28), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-725569) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02267, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove30), (EN.Certificate.SharedKeys.v05334, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove31), (EN.Certificate.SharedKeys.v06628, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove32), (EN.Certificate.SharedKeys.v07544, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove33), (EN.Certificate.SharedKeys.v09083, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove34), (EN.Certificate.SharedKeys.v08825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove35), (EN.Certificate.SharedKeys.v09312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove36), (EN.Certificate.SharedKeys.v12115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove37), (EN.Certificate.SharedKeys.v12230, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove38), (EN.Certificate.SharedKeys.v09964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove16), (EN.Certificate.SharedKeys.v12719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove17), (EN.Certificate.SharedKeys.v11056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove20), (EN.Certificate.SharedKeys.v13451, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove21), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove24), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove25), (EN.Certificate.SharedKeys.v14046, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove28), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-725569) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (307125) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1783, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02272, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove13), (EN.Certificate.SharedKeys.v04638, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove39), (EN.Certificate.SharedKeys.v06628, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove32), (EN.Certificate.SharedKeys.v06628, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove40), (EN.Certificate.SharedKeys.v09083, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove34), (EN.Certificate.SharedKeys.v06774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove41), (EN.Certificate.SharedKeys.v09312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove36), (EN.Certificate.SharedKeys.v09312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove42), (EN.Certificate.SharedKeys.v12230, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove38), (EN.Certificate.SharedKeys.v12441, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove15), (EN.Certificate.SharedKeys.v12719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove17), (EN.Certificate.SharedKeys.v12719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove19), (EN.Certificate.SharedKeys.v13451, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove21), (EN.Certificate.SharedKeys.v13012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove23), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove25), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove27), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (120153) 33554432, #[(⟨5, 187, 5, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 187, 5, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 758, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5875, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5879, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02264, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove13), (EN.Certificate.SharedKeys.v05830, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove43), (EN.Certificate.SharedKeys.v06774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove41), (EN.Certificate.SharedKeys.v08825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove35), (EN.Certificate.SharedKeys.v09312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove36), (EN.Certificate.SharedKeys.v08825, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove44), (EN.Certificate.SharedKeys.v09312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove42), (EN.Certificate.SharedKeys.v12115, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove37), (EN.Certificate.SharedKeys.v12230, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove38), (EN.Certificate.SharedKeys.v12757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove22), (EN.Certificate.SharedKeys.v13012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove23), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove24), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove25), (EN.Certificate.SharedKeys.v13612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove26), (EN.Certificate.SharedKeys.v13815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove27), (EN.Certificate.SharedKeys.v14046, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove28), (EN.Certificate.SharedKeys.v14322, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3828947) 33554432, #[(⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15340, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08655, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove45), (EN.Certificate.SharedKeys.v17785, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove46), (EN.Certificate.SharedKeys.v19543, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove47), (EN.Certificate.SharedKeys.v19543, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove48), (EN.Certificate.SharedKeys.v20952, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove49), (EN.Certificate.SharedKeys.v22708, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove50), (EN.Certificate.SharedKeys.v26765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove51), (EN.Certificate.SharedKeys.v26765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove52), (EN.Certificate.SharedKeys.v30773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove53), (EN.Certificate.SharedKeys.v22904, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove54), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove55), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove56), (EN.Certificate.SharedKeys.v31010, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove57), (EN.Certificate.SharedKeys.v30450, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove58), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove59), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove60), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove61), (EN.Certificate.SharedKeys.v32046, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove62), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove63), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove64), (EN.Certificate.SharedKeys.v33146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove65), (EN.Certificate.SharedKeys.v38144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove66), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove67), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove68), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove69), (EN.Certificate.SharedKeys.v38254, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove70), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove71), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove72), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove73), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove74), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove75), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove76), (EN.Certificate.SharedKeys.v38721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (21395) 16777216, #[(⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08654, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove78), (EN.Certificate.SharedKeys.v18139, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove79), (EN.Certificate.SharedKeys.v19543, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove47), (EN.Certificate.SharedKeys.v20026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove80), (EN.Certificate.SharedKeys.v20952, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove49), (EN.Certificate.SharedKeys.v24734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove81), (EN.Certificate.SharedKeys.v26765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove51), (EN.Certificate.SharedKeys.v28125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove82), (EN.Certificate.SharedKeys.v30773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove53), (EN.Certificate.SharedKeys.v26518, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove83), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove55), (EN.Certificate.SharedKeys.v30883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove84), (EN.Certificate.SharedKeys.v31010, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove57), (EN.Certificate.SharedKeys.v34739, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove85), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove59), (EN.Certificate.SharedKeys.v37872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove86), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove61), (EN.Certificate.SharedKeys.v27532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove87), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove63), (EN.Certificate.SharedKeys.v29692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove88), (EN.Certificate.SharedKeys.v33146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove65), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove89), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove67), (EN.Certificate.SharedKeys.v37026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove90), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove69), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove91), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove71), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove92), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove73), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove93), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove75), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove94), (EN.Certificate.SharedKeys.v38721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (21395) 16777216, #[(⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6830, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7861, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15340, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113640, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2311553) 33554432, #[(⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39463, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44461, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08653, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove45), (EN.Certificate.SharedKeys.v21666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove95), (EN.Certificate.SharedKeys.v22708, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove50), (EN.Certificate.SharedKeys.v24734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove81), (EN.Certificate.SharedKeys.v26765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove51), (EN.Certificate.SharedKeys.v24734, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove96), (EN.Certificate.SharedKeys.v26765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove52), (EN.Certificate.SharedKeys.v28125, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove82), (EN.Certificate.SharedKeys.v30773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove53), (EN.Certificate.SharedKeys.v25076, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove97), (EN.Certificate.SharedKeys.v30450, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove58), (EN.Certificate.SharedKeys.v34739, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove85), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove59), (EN.Certificate.SharedKeys.v34739, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove98), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove60), (EN.Certificate.SharedKeys.v37872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove86), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove61), (EN.Certificate.SharedKeys.v23546, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove99), (EN.Certificate.SharedKeys.v38144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove66), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove89), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove67), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove100), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove68), (EN.Certificate.SharedKeys.v37026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove90), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove69), (EN.Certificate.SharedKeys.v32364, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove101), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove74), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove93), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove75), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove102), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove76), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove94), (EN.Certificate.SharedKeys.v38721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove77)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6043247) 67108864, #[(⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44024, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48116, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111594, 7, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113640, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08652, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove45), (EN.Certificate.SharedKeys.v21904, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove103), (EN.Certificate.SharedKeys.v22904, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove54), (EN.Certificate.SharedKeys.v26518, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove83), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove55), (EN.Certificate.SharedKeys.v26518, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove104), (EN.Certificate.SharedKeys.v27002, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove56), (EN.Certificate.SharedKeys.v30883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove84), (EN.Certificate.SharedKeys.v31010, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove57), (EN.Certificate.SharedKeys.v25076, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove97), (EN.Certificate.SharedKeys.v30450, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove58), (EN.Certificate.SharedKeys.v34739, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove85), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove59), (EN.Certificate.SharedKeys.v34739, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove98), (EN.Certificate.SharedKeys.v36809, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove60), (EN.Certificate.SharedKeys.v37872, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove86), (EN.Certificate.SharedKeys.v37923, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove61), (EN.Certificate.SharedKeys.v31300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove105), (EN.Certificate.SharedKeys.v38254, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove70), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove91), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove71), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove106), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove72), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove92), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove73), (EN.Certificate.SharedKeys.v32364, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove101), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove74), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove93), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove75), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove102), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove76), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove94), (EN.Certificate.SharedKeys.v38721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove77)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-131511) 16777216, #[(⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1780, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39664, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44857, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113961, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113963, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111979, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113971, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113975, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113977, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113982, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove45), (EN.Certificate.SharedKeys.v22677, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove107), (EN.Certificate.SharedKeys.v32046, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove62), (EN.Certificate.SharedKeys.v27532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove87), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove63), (EN.Certificate.SharedKeys.v27532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove108), (EN.Certificate.SharedKeys.v32184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove64), (EN.Certificate.SharedKeys.v29692, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove88), (EN.Certificate.SharedKeys.v33146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove65), (EN.Certificate.SharedKeys.v23546, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove99), (EN.Certificate.SharedKeys.v38144, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove66), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove89), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove67), (EN.Certificate.SharedKeys.v32261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove100), (EN.Certificate.SharedKeys.v38172, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove68), (EN.Certificate.SharedKeys.v37026, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove90), (EN.Certificate.SharedKeys.v38232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove69), (EN.Certificate.SharedKeys.v31300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove105), (EN.Certificate.SharedKeys.v38254, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove70), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove91), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove71), (EN.Certificate.SharedKeys.v38285, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove106), (EN.Certificate.SharedKeys.v38349, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove72), (EN.Certificate.SharedKeys.v38394, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove92), (EN.Certificate.SharedKeys.v38445, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove73), (EN.Certificate.SharedKeys.v32364, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove101), (EN.Certificate.SharedKeys.v38493, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove74), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove93), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove75), (EN.Certificate.SharedKeys.v38530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove102), (EN.Certificate.SharedKeys.v38606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove76), (EN.Certificate.SharedKeys.v38660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove94), (EN.Certificate.SharedKeys.v38721, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove77)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-453037) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v10625, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11304, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12674, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13724, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13464, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14603, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-149059) 8388608, #[(⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02941, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05743, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07983, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v11304, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13289, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14210, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14603, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-791883) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02936, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06616, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07951, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10625, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11304, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13724, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13289, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14210, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-505543) 67108864, #[(⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02932, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07983, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12674, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13236, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13724, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10685, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14210, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-17623) 1048576, #[(⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08868, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12711, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13289, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10685, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11396, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14210, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13464, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14603, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v15017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15361, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-341231) 33554432, #[(⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19550, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19605, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20953, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22764, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22955, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27014, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32276, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32680, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38298, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39087, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39231, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39400, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39569, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-864673) 33554432, #[(⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08661, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19550, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20072, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20953, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24811, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27014, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v30891, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27645, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32276, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39087, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39400, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-134973) 8388608, #[(⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18542, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19605, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20072, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20953, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26428, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26718, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30891, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28512, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32680, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39087, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39478, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39569, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-522891) 67108864, #[(⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08659, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21888, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22764, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24811, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26428, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28201, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32262, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39231, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39400, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39478, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39569, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-348357) 67108864, #[(⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08658, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22522, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22955, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26542, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27014, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v26718, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27052, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30891, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28184, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30530, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34878, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36817, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36863, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37873, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38298, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39087, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39231, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39400, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39478, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39569, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-283911) 67108864, #[(⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08657, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26527, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27645, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32276, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28512, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32680, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33239, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32262, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38729, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37150, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38256, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38298, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38839, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38918, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38996, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39087, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39153, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39231, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39309, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39400, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39478, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39569, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39660, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39765, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-32835) 8388608, #[(⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03005, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v10646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11337, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12619, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove205), (EN.Certificate.SharedKeys.v13270, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13471, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14620, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove206), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (48795) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07977, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v08003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove111), (EN.Certificate.SharedKeys.v11337, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13270, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13301, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14620, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-646783) 33554432, #[(⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06630, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07977, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10273, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11337, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12718, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13301, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-598709) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03008, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06538, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v08003, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10273, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12619, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove205), (EN.Certificate.SharedKeys.v13270, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13757, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14204, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10601, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove206), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2927423) 67108864, #[(⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03004, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08882, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10173, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12718, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13301, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10601, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11409, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14223, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13471, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14620, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v15012, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14796, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove206), (EN.Certificate.SharedKeys.v15034, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15397, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-876135) 33554432, #[(⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08669, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17787, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19551, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20954, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22956, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27015, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30520, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32284, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32685, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33248, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38299, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38919, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39088, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39401, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39570, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1383649) 67108864, #[(⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08668, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18160, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19551, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20077, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20954, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26543, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27015, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v30892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27653, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32284, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33248, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38797, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38997, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39088, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39310, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39401, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39661, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-221375) 2097152, #[(⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08667, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18543, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19606, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20077, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20954, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26429, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28517, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32685, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33248, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37069, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38919, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38997, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39088, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39479, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39570, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39661, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5171149) 67108864, #[(⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08666, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21862, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24815, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26429, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28208, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30520, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37069, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39310, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39401, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39479, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39570, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39661, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3219869) 67108864, #[(⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08665, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22523, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22956, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26543, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27015, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v26719, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27054, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30892, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31019, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28142, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30520, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34880, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36818, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37874, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37926, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38299, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38797, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38919, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38997, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39088, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39310, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39401, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39479, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39570, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39661, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4986905) 67108864, #[(⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26531, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32097, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27653, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32284, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28517, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32685, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29773, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33248, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35027, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37069, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38774, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38257, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38299, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38797, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38840, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38919, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38997, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39088, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39232, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39310, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39401, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39479, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39570, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39661, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-812241) 67108864, #[(⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08676, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19553, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20955, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26842, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27016, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32684, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38841, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38920, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39233, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39571, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2044047) 67108864, #[(⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08675, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18161, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19553, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20078, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20955, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24818, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27016, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35029, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38798, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38841, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38998, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1912655) 67108864, #[(⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08674, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18544, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20078, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20955, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26430, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26842, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26720, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28515, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32684, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37070, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38920, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38998, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39480, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39571, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3049171) 67108864, #[(⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08673, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21889, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22766, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24818, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26776, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26430, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26842, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28209, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32248, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35029, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37070, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39233, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39480, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39571, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-916837) 33554432, #[(⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08672, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22524, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22958, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26544, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27016, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v26720, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27055, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30893, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31020, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28185, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30532, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34883, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36781, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36866, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37875, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37927, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38258, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38798, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38841, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38920, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38998, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39233, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39480, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39571, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-727239) 16777216, #[(⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08671, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26501, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32096, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27651, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32283, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28515, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32684, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29772, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33247, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32248, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove208), (EN.Certificate.SharedKeys.v35029, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38199, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37070, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove209), (EN.Certificate.SharedKeys.v37159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38775, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38258, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38300, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38798, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38841, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38920, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38998, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39089, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39155, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39233, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39402, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39480, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39571, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39662, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-417825) 33554432, #[(⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02824, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08683, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v10443, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11265, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12603, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13637, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13504, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-482421) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02836, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05701, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07925, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v11265, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10119, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-89365) 4194304, #[(⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02831, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06441, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10443, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11265, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13637, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12658, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13676, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-740745) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02827, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06601, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07925, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10747, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12603, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13154, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13637, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14066, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13676, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-695371) 67108864, #[(⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02823, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10119, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12658, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13203, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11354, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13676, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14123, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13504, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14691, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14895, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14788, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15140, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15302, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32951) 33554432, #[(⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08683, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17789, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19554, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19609, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20956, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26843, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22962, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30539, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove213), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32083, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v38749, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38303, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38845, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39090, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39403, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39572, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-182695) 33554432, #[(⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08682, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19554, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20065, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20956, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24812, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26546, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v30894, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove213), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35013, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38749, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38845, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38999, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39090, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39403, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39663, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (9899) 4194304, #[(⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08681, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18516, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19609, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20065, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20956, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26431, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26843, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26722, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30894, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28482, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38749, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38999, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39090, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39481, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39572, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39663, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-30719) 4194304, #[(⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08680, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21890, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22770, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24812, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26777, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26431, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26843, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28191, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30779, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30539, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove213), (EN.Certificate.SharedKeys.v36782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32257, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35013, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38749, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39403, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39481, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39572, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39663, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-317647) 33554432, #[(⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08679, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22528, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22962, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26546, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27017, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove151), (EN.Certificate.SharedKeys.v26722, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30894, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31021, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28186, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30539, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34879, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36821, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove213), (EN.Certificate.SharedKeys.v36782, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36867, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37876, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37929, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38303, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38845, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38999, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39090, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39403, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39481, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39572, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39663, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1202617) 67108864, #[(⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08678, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26516, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32083, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27636, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32266, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28482, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29755, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33228, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32257, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38147, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35013, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38183, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37056, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38723, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37129, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38749, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38261, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38303, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38845, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38881, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38924, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v38999, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39090, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39156, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39312, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39403, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39481, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39572, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39663, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39768, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-999307) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02842, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08690, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10068, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12653, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10632, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13511, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove214), (EN.Certificate.SharedKeys.v14612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-211079) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02856, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v05707, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove126), (EN.Certificate.SharedKeys.v07887, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v07919, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10753, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10078, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v11276, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v14071, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10068, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v13198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v11311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v14117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-286641) 33554432, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06595, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove138), (EN.Certificate.SharedKeys.v07919, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove128), (EN.Certificate.SharedKeys.v10234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10753, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v12608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13643, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14071, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v10632, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11311, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-73677) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02851, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v06447, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove134), (EN.Certificate.SharedKeys.v07887, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove127), (EN.Certificate.SharedKeys.v10234, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove135), (EN.Certificate.SharedKeys.v10753, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove129), (EN.Certificate.SharedKeys.v10454, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11276, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v13643, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14071, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v12653, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13198, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v13670, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14117, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v14703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1001751) 67108864, #[(⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02844, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08819, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove110), (EN.Certificate.SharedKeys.v10078, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove210), (EN.Certificate.SharedKeys.v10454, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove112), (EN.Certificate.SharedKeys.v11276, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove113), (EN.Certificate.SharedKeys.v12608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove114), (EN.Certificate.SharedKeys.v13159, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove115), (EN.Certificate.SharedKeys.v13643, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove116), (EN.Certificate.SharedKeys.v14071, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove117), (EN.Certificate.SharedKeys.v13511, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove214), (EN.Certificate.SharedKeys.v14612, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove211), (EN.Certificate.SharedKeys.v14703, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14907, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14964, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove212), (EN.Certificate.SharedKeys.v15146, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15308, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1564747) 67108864, #[(⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08690, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v17790, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove142), (EN.Certificate.SharedKeys.v19555, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v19613, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20957, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v22767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v26778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v30780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v22963, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v27018, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v27061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v30533, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v32278, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v32681, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v33241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v38158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38305, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39404, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39573, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-49261) 8388608, #[(⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08689, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove174), (EN.Certificate.SharedKeys.v19555, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove143), (EN.Certificate.SharedKeys.v20073, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20957, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v24802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v28202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26547, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27018, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v30896, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v34865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v37877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v27646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32278, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v29767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v35006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38804, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v39000, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39313, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39404, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1149895) 67108864, #[(⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7158, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08688, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v18545, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove190), (EN.Certificate.SharedKeys.v19613, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove144), (EN.Certificate.SharedKeys.v20073, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove175), (EN.Certificate.SharedKeys.v20957, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove145), (EN.Certificate.SharedKeys.v26435, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v26727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30896, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v36786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v28513, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32681, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v37062, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38885, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39000, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39482, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39573, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-206661) 33554432, #[(⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08687, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v21870, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove198), (EN.Certificate.SharedKeys.v22767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove146), (EN.Certificate.SharedKeys.v24802, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove176), (EN.Certificate.SharedKeys.v26778, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove147), (EN.Certificate.SharedKeys.v26435, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove191), (EN.Certificate.SharedKeys.v26847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove148), (EN.Certificate.SharedKeys.v28202, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove177), (EN.Certificate.SharedKeys.v30780, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove149), (EN.Certificate.SharedKeys.v28151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30533, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v32218, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37062, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v39157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39313, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39404, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39482, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39573, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-302221) 33554432, #[(⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39658, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44026, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111595, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111594, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113641, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113643, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08686, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v22529, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove202), (EN.Certificate.SharedKeys.v22963, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove150), (EN.Certificate.SharedKeys.v26547, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove178), (EN.Certificate.SharedKeys.v27018, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove207), (EN.Certificate.SharedKeys.v26727, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove192), (EN.Certificate.SharedKeys.v27061, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove152), (EN.Certificate.SharedKeys.v30896, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove179), (EN.Certificate.SharedKeys.v31024, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove153), (EN.Certificate.SharedKeys.v28151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove199), (EN.Certificate.SharedKeys.v30533, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove154), (EN.Certificate.SharedKeys.v34865, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove180), (EN.Certificate.SharedKeys.v36820, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove155), (EN.Certificate.SharedKeys.v36786, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove193), (EN.Certificate.SharedKeys.v36871, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove156), (EN.Certificate.SharedKeys.v37877, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove181), (EN.Certificate.SharedKeys.v37930, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove157), (EN.Certificate.SharedKeys.v38263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38305, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38804, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38885, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39000, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39313, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39404, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39482, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39573, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1644091) 67108864, #[(⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44349, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113963, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114029, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114031, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114037, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v08685, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove141), (EN.Certificate.SharedKeys.v26522, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove204), (EN.Certificate.SharedKeys.v32092, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove158), (EN.Certificate.SharedKeys.v27646, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove182), (EN.Certificate.SharedKeys.v32278, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove159), (EN.Certificate.SharedKeys.v28513, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove194), (EN.Certificate.SharedKeys.v32681, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove160), (EN.Certificate.SharedKeys.v29767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove183), (EN.Certificate.SharedKeys.v33241, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove161), (EN.Certificate.SharedKeys.v32218, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove200), (EN.Certificate.SharedKeys.v38158, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove162), (EN.Certificate.SharedKeys.v35006, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove184), (EN.Certificate.SharedKeys.v38193, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove163), (EN.Certificate.SharedKeys.v37062, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove195), (EN.Certificate.SharedKeys.v38730, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove164), (EN.Certificate.SharedKeys.v37151, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove185), (EN.Certificate.SharedKeys.v38767, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove165), (EN.Certificate.SharedKeys.v38263, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove203), (EN.Certificate.SharedKeys.v38305, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove166), (EN.Certificate.SharedKeys.v38804, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove186), (EN.Certificate.SharedKeys.v38847, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove167), (EN.Certificate.SharedKeys.v38885, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove196), (EN.Certificate.SharedKeys.v38928, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove168), (EN.Certificate.SharedKeys.v39000, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove187), (EN.Certificate.SharedKeys.v39091, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove169), (EN.Certificate.SharedKeys.v39157, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove201), (EN.Certificate.SharedKeys.v39235, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove170), (EN.Certificate.SharedKeys.v39313, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove188), (EN.Certificate.SharedKeys.v39404, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove171), (EN.Certificate.SharedKeys.v39482, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove197), (EN.Certificate.SharedKeys.v39573, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove172), (EN.Certificate.SharedKeys.v39664, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove189), (EN.Certificate.SharedKeys.v39769, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove173)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-91009) 8388608, #[(⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02947, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove109), (EN.Certificate.SharedKeys.v08697, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove140), (EN.Certificate.SharedKeys.v10075, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove130), (EN.Certificate.SharedKeys.v12681, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove136), (EN.Certificate.SharedKeys.v13249, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove131), (EN.Certificate.SharedKeys.v10639, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove139), (EN.Certificate.SharedKeys.v11317, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove132), (EN.Certificate.SharedKeys.v13731, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove137), (EN.Certificate.SharedKeys.v14179, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove133), (EN.Certificate.SharedKeys.v13483, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove118), (EN.Certificate.SharedKeys.v14608, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove119), (EN.Certificate.SharedKeys.v14735, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove120), (EN.Certificate.SharedKeys.v14968, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove121), (EN.Certificate.SharedKeys.v14737, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove122), (EN.Certificate.SharedKeys.v14970, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove123), (EN.Certificate.SharedKeys.v15205, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove124), (EN.Certificate.SharedKeys.v15367, EN.Certificate.ReplayDegreeMaskMoves.Rows10368.maskMove125)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10416
end
